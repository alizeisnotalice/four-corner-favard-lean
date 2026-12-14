import Favard.BlockVarianceYoung

/-! Removing the cutoff from the first moment, with explicit energy and wall terms. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal
namespace Favard

theorem blockExpWeight_le_one {q z : ℝ} (hq : 0≤q) (hz : 0≤z) :
    Real.exp (-q*z) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hq hz])

private theorem blockExpWeight_defect {q z : ℝ} : 1-Real.exp (-q*z) ≤ q*z := by
  linarith only [Real.add_one_le_exp (-q*z)]

theorem blockExpWeight_sub {q a b : ℝ} (hq : 0≤q) (ha : 0≤a) (hb : 0≤b) :
    |Real.exp (-q*a)-Real.exp (-q*b)| ≤ q*|a-b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hab)
  have hm : -q*b ≤ -q*a := by nlinarith only [mul_nonneg hq (sub_nonneg.mpr hab)]
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hm)), abs_of_nonpos (sub_nonpos.mpr hab)]
  have he : Real.exp (-q*b) = Real.exp (-q*a)*Real.exp (-q*(b-a)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he]
  calc
    _ = Real.exp (-q*a)*(1-Real.exp (-q*(b-a))) := by ring
    _ ≤ 1*(1-Real.exp (-q*(b-a))) := by
      exact mul_le_mul_of_nonneg_right (blockExpWeight_le_one hq ha)
        (sub_nonneg.mpr (blockExpWeight_le_one hq (sub_nonneg.mpr hab)))
    _ ≤ _ := by rw [one_mul, neg_sub]; exact blockExpWeight_defect

theorem blockWallLoss_sq (j : ℕ) (t : ℝ) (A : ℝ≥0) (hA : 0 < A) :
    Integrable (fun x => (1-blockWallCut j t A x)^2) ∧
    (∫ x, (1-blockWallCut j t A x)^2) ≤ 4*(4:ℝ)^j/(A:ℝ) := by
  let s := {x | blockWallCut j t A x < 1}
  have hs : MeasurableSet s := measurableSet_lt (blockWallCut_lipschitz j t A).continuous.measurable measurable_const
  obtain ⟨hfin,hvol⟩ := blockWallCut_measure j t A hA
  have h1 : Integrable (s.indicator fun _ => (1:ℝ)) := (integrable_indicator_iff hs).2 (integrableOn_const (C := (1:ℝ)) hfin)
  have hbound (x : ℝ) : (1-blockWallCut j t A x)^2 ≤ s.indicator (fun _ => (1:ℝ)) x := by
    have hcut := blockWallCut_mem j t A x
    by_cases hx : x∈s
    · rw [indicator_of_mem hx]
      nlinarith only [hcut.1,hcut.2,mul_nonneg hcut.1 (sub_nonneg.mpr hcut.2)]
    · rw [indicator_of_notMem hx]
      have hge : 1 ≤ blockWallCut j t A x := le_of_not_gt hx
      rw [le_antisymm hcut.2 hge]; norm_num
  have hm : Measurable (fun x => (1-blockWallCut j t A x)^2) :=
    (measurable_const.sub (blockWallCut_lipschitz j t A).continuous.measurable).pow_const 2
  have hi := h1.mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hbound x)
  refine ⟨hi,(integral_mono hi h1 hbound).trans ?_⟩
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
  exact hvol

theorem blockWallLoss_scale (u d : ℕ) (hd : 2*d ≤ u) :
    4*(4:ℝ)^(u-2*d)/(4:ℝ)^(u-d) = 4*((4:ℝ)^d)⁻¹ := by
  rw [show u-d=(u-2*d)+d by omega,pow_add]
  field_simp

/-- The whole-line mass cost of the wall, estimated independently of the block change. -/
def blockVarianceWallMass (u d : ℕ) (t η : ℝ) : ℝ :=
  (η*energy u t + η⁻¹ * (4*((4:ℝ)^d)⁻¹))/2

theorem blockVarianceWallMass_bound (u d : ℕ) (hd : 2*d ≤ u) (t : ℝ) {η : ℝ} (hη : 0<η) :
    (∫ x, Z u t x*(1-blockWallCut (u-2*d) t ((4:ℝ≥0)^(u-d)) x)) ≤ blockVarianceWallMass u d t η := by
  let A : ℝ≥0 := (4:ℝ≥0)^(u-d)
  let χ := blockWallCut (u-2*d) t A
  obtain ⟨hi,hv⟩ := blockWallLoss_sq (u-2*d) t A (by positivity)
  have hv' : (∫ x, (1-χ x)^2) ≤ (4:ℝ)*((4:ℝ)^d)⁻¹ := by
    simpa only [A,NNReal.coe_pow,NNReal.coe_ofNat,blockWallLoss_scale u d hd] using hv
  have h := blockIntegral_young (integrable_Z_sq u t) hi hη
  simp_rw [abs_of_nonneg (mul_nonneg (Z_nonneg u t _) (sub_nonneg.mpr (blockWallCut_mem _ _ _ _).2))] at h
  exact h.trans (by dsimp [blockVarianceWallMass,energy]; gcongr)

/-- The cost of comparing cutoff-delayed and current uncut first moments. -/
def blockVarianceFirstBudget (u d : ℕ) (t q η ρ : ℝ) : ℝ :=
  blockVarianceWallMass u d t η +
  q * (ρ*energy u t + ρ⁻¹ * blockChangeMoment (u-2*d) u t)/2

/-- The mass lost by the auxiliary exponential and the cutoff together. -/
def blockVarianceAuxBudget (u d : ℕ) (t q₀ η : ℝ) : ℝ :=
  blockVarianceWallMass u d t η + q₀*(energy u t+energy (u-2*d) t)/2

private theorem blockVariance_integrable_weight {f : ℝ → ℝ} (hf : Integrable f)
    {g : ℝ → ℝ} (hg : Measurable g) (hb : ∀ x, g x ∈ Icc (0:ℝ) 1) :
    Integrable (fun x => g x*f x) :=
  hf.bdd_mul hg.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]; exact (hb x).2)

theorem blockVariance_measurable_Z (j : ℕ) : Measurable (fun tx : ℝ × ℝ => Z j tx.1 tx.2) := by
  have hshift : Measurable normShift := (measurable_const.mul measurable_id).div
    (measurable_const.add measurable_id)
  induction j with
  | zero => exact (measurable_const.indicator measurableSet_Icc).comp measurable_snd
  | succ j ih =>
    have hx : Measurable (fun tx : ℝ × ℝ => 4*tx.2) := measurable_const.mul measurable_snd
    have hs : Measurable (fun tx : ℝ × ℝ => normShift tx.1) := hshift.comp measurable_fst
    simp_rw [Z_succ]
    exact (((ih.comp (measurable_fst.prodMk hx)).add
      (ih.comp (measurable_fst.prodMk (hx.sub hs)))).add
      (ih.comp (measurable_fst.prodMk (hx.sub (measurable_const.sub hs))))).add
      (ih.comp (measurable_fst.prodMk (hx.sub measurable_const)))

theorem blockVariance_integrable_expWeight {f : ℝ → ℝ} (hf : Integrable f)
    (j : ℕ) (t : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun x => Real.exp (-q*Z j t x)*f x) :=
  blockVariance_integrable_weight hf (Real.measurable_exp.comp (measurable_const.mul ((blockVariance_measurable_Z j).comp (measurable_const.prodMk measurable_id))))
    (fun x => ⟨(Real.exp_pos _).le,blockExpWeight_le_one hq (Z_nonneg _ _ _)⟩)

theorem blockVariance_integrable_cutWeight {f : ℝ → ℝ} (hf : Integrable f)
    (u d : ℕ) (t : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun x => blockDelayedTest u d t q x*f x) := by
  obtain ⟨hc,hL⟩ := blockDelayedTest_bounds u d (t := t) hq
  exact blockVariance_integrable_weight hf hL.continuous.measurable hc

theorem blockVariance_integrable_wallMass (u d : ℕ) (t : ℝ) :
    Integrable (fun x => Z u t x*(1-blockWallCut (u-2*d) t ((4:ℝ≥0)^(u-d)) x)) := by
  have h := blockVariance_integrable_weight (integrable_Z u t)
    (measurable_const.sub (blockWallCut_lipschitz (u-2*d) t ((4:ℝ≥0)^(u-d))).continuous.measurable)
    (fun x => by
      have hc := blockWallCut_mem (u-2*d) t ((4:ℝ≥0)^(u-d)) x
      exact ⟨sub_nonneg.mpr hc.2, sub_le_self _ hc.1⟩)
  simpa only [Pi.sub_apply, mul_comm] using h

theorem blockVarianceFirst_bound (u d : ℕ) (hd : 2*d ≤ u) (t : ℝ) {q η ρ : ℝ}
    (hq : 0≤q) (hη : 0<η) (hρ : 0<ρ) :
    |(∫ x, blockDelayedTest u d t q x*Z u t x) - ∫ x, Real.exp (-q*Z u t x)*Z u t x| ≤
      blockVarianceFirstBudget u d t q η ρ := by
  let χ := blockWallCut (u-2*d) t ((4:ℝ≥0)^(u-d))
  let e (j : ℕ) (x : ℝ) := Real.exp (-q*Z j t x)
  let X := Z u t
  let A : ℝ → ℝ := fun x => X x*(1-χ x)
  let B : ℝ → ℝ := fun x => |X x*blockCountChange (u-2*d) u t x|
  let F : ℝ → ℝ := fun x => blockDelayedTest u d t q x*X x-e u x*X x
  have hiA : Integrable A := blockVariance_integrable_wallMass u d t
  have hiB : Integrable B := ((integrable_Z _ _).mul_bdd
    (integrable_blockCountChange _ _ _).aestronglyMeasurable
    (Eventually.of_forall (blockCountChange_abs (u-2*d) u t))).abs
  have hiF : Integrable F := (blockVariance_integrable_cutWeight (integrable_Z _ _) u d t hq).sub
    (blockVariance_integrable_expWeight (integrable_Z _ _) u t hq)
  have hpoint (x : ℝ) : |F x| ≤ A x + q*B x := by
    have hx := Z_nonneg u t x
    have hc := blockWallCut_mem (u-2*d) t ((4:ℝ≥0)^(u-d)) x
    have heq : F x = ((χ x-1)*e (u-2*d) x)*X x + (e (u-2*d) x-e u x)*X x := by
      dsimp [F,blockDelayedTest,blockWallTest,χ,e]; ring
    rw [heq]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_nonpos (sub_nonpos.mpr hc.2), abs_of_pos (Real.exp_pos _), abs_of_nonneg hx]
      have h := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sub_nonneg.mpr hc.2)
        (blockExpWeight_le_one hq (Z_nonneg (u-2*d) t x))) hx
      dsimp [A,X,e,χ] at *
      linarith only [h]
    · rw [abs_mul,abs_of_nonneg hx]
      have h := mul_le_mul_of_nonneg_right (blockExpWeight_sub hq (Z_nonneg (u-2*d) t x) hx) hx
      dsimp [B,e,X,blockCountChange] at *
      rw [abs_mul, abs_of_nonneg hx,abs_sub_comm (Z u t x)]
      exact h.trans_eq (by ring)
  rw [← integral_sub (blockVariance_integrable_cutWeight (integrable_Z _ _) u d t hq)
    (blockVariance_integrable_expWeight (integrable_Z _ _) u t hq)]
  refine abs_integral_le_integral_abs.trans ((integral_mono hiF.abs (hiA.add (hiB.const_mul q)) hpoint).trans ?_)
  change (∫ x, A x+q*B x) ≤ _
  rw [integral_add hiA (hiB.const_mul q),integral_const_mul]
  have hB := blockIntegral_young (integrable_Z_sq u t) (integrable_blockChangeSq (u-2*d) u t) hρ
  change (∫ x,A x)+q*(∫ x,B x) ≤ _
  dsimp only [blockVarianceFirstBudget]
  have hmass := blockVarianceWallMass_bound u d hd t hη
  change (∫ x,A x) ≤ _ at hmass
  have hB' : (∫ x,B x) ≤ (ρ*energy u t+ρ⁻¹*blockChangeMoment (u-2*d) u t)/2 := hB
  linarith only [hmass,mul_le_mul_of_nonneg_left hB' hq]

theorem blockVarianceAux_bound (u d : ℕ) (hd : 2*d ≤ u) (t : ℝ) {q₀ η : ℝ}
    (hq₀ : 0≤q₀) (hη : 0<η) :
    1-(∫ x, blockDelayedTest u d t q₀ x*Z u t x) ≤ blockVarianceAuxBudget u d t q₀ η := by
  let χ := blockWallCut (u-2*d) t ((4:ℝ≥0)^(u-d))
  let X := Z u t
  let Y := Z (u-2*d) t
  let A : ℝ → ℝ := fun x => X x*(1-χ x)
  let B : ℝ → ℝ := fun x => (X x^2+Y x^2)/2
  have hiA : Integrable A := blockVariance_integrable_wallMass u d t
  have hiB : Integrable B := ((integrable_Z_sq u t).add (integrable_Z_sq (u-2*d) t)).div_const 2
  have hiF := (integrable_Z u t).sub
    (blockVariance_integrable_cutWeight (integrable_Z u t) u d t hq₀)
  rw [← integral_Z u t, ← integral_sub (integrable_Z u t)
    (blockVariance_integrable_cutWeight (integrable_Z _ _) u d t hq₀)]
  refine (integral_mono hiF (hiA.add (hiB.const_mul q₀)) (fun x => ?_)).trans ?_
  · change X x-blockDelayedTest u d t q₀ x*X x ≤ A x+q₀*B x
    have hx := Z_nonneg u t x
    have hy := Z_nonneg (u-2*d) t x
    have hc := blockWallCut_mem (u-2*d) t ((4:ℝ≥0)^(u-d)) x
    have he : X x-blockDelayedTest u d t q₀ x*X x = A x + χ x*X x*(1-Real.exp (-q₀*Y x)) := by
      dsimp [A,blockDelayedTest,blockWallTest,χ,Y]; ring
    rw [he]
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left blockExpWeight_defect (mul_nonneg hc.1 hx)).trans ?_)
    have hb : X x*Y x ≤ B x := by dsimp [B]; nlinarith only [sq_nonneg (X x-Y x)]
    have hχ : χ x*(X x*Y x) ≤ X x*Y x := mul_le_of_le_one_left (mul_nonneg hx hy) hc.2
    calc
      χ x * X x * (q₀ * Y x) = q₀*(χ x*(X x*Y x)) := by ring
      _ ≤ q₀*B x := mul_le_mul_of_nonneg_left (hχ.trans hb) hq₀
  · change (∫ x, A x+q₀*B x) ≤ _
    rw [integral_add hiA (hiB.const_mul q₀),integral_const_mul]
    change (∫ x,A x)+q₀*(∫ x,(X x^2+Y x^2)/2) ≤ _
    rw [integral_div,integral_add (integrable_Z_sq u t) (integrable_Z_sq (u-2*d) t)]
    have hmass := blockVarianceWallMass_bound u d hd t hη
    exact (add_le_add hmass le_rfl).trans_eq (by dsimp [blockVarianceAuxBudget,energy,X,Y]; ring)

end Favard
