import Favard.RefinedMomentKernelMoments
import Favard.RefinedMomentKernelShell
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Summation of the actual (5/2) multiplier estimates over all frequencies. -/
noncomputable section
open MeasureTheory Set Complex
open scoped SchwartzMap ComplexConjugate
namespace Favard

theorem refinedDiffMultiplier_joint_measurable :
    Measurable (fun p : ℝ × ℝ => refinedDiffMultiplier p.1 p.2) := by
  let X := projectionValue 0
  let Y := fun ω => 2*projectionValue 1 ω-X ω
  have hX : Measurable X := measurable_projectionValue 0
  have hY : Measurable Y := (measurable_projectionValue 1).const_mul 2 |>.sub hX
  let T := fun p : (ℝ × ℝ) × CornerStream => (X p.2+p.1.1*Y p.2)/(1+p.1.1)
  have hT : Measurable T :=
    ((hX.comp measurable_snd).add
      ((measurable_fst.comp measurable_fst).mul (hY.comp measurable_snd))).div
      (measurable_const.add (measurable_fst.comp measurable_fst))
  let F := fun p : (ℝ × ℝ) × CornerStream => refinedKernelPhase (p.1.2*T p)
  have hF : Measurable F := refinedKernelPhase_continuous.measurable.comp
    ((measurable_snd.comp measurable_fst).mul hT)
  have he (p : ℝ × ℝ) : refinedProjectedChar p.1 p.2 = ∫ ω, F (p,ω) ∂cornerStreamLaw := by
    unfold refinedProjectedChar projectionLaw
    have hI : AEStronglyMeasurable (fun x : ℝ => refinedKernelPhase (p.2*x))
        (Measure.map (projectionValue p.1) cornerStreamLaw) :=
      (refinedKernelPhase_continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    rw [integral_map (measurable_projectionValue _).aemeasurable hI]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ω => by
      have hxy : projectionValue p.1 ω = T (p,ω) := by
        dsimp [T,X,Y]
        unfold projectionValue
        norm_num
        ring
      change refinedKernelPhase (p.2*projectionValue p.1 ω) = refinedKernelPhase (p.2*T (p,ω))
      rw [hxy]
  have hM : Measurable (fun p : ℝ × ℝ => refinedProjectedChar p.1 p.2) := by
    simp_rw [he]
    exact hF.stronglyMeasurable.integral_prod_right'.measurable
  exact hM.norm.pow_const 2

theorem refinedDiffMultiplier_even (t : ℝ) : Function.Even (refinedDiffMultiplier t) := by
  intro ξ
  unfold refinedDiffMultiplier refinedProjectedChar
  simp only [neg_mul,refinedKernelPhase_neg,integral_conj,Complex.norm_conj]

/-- The actual higher smoothed spectral moment for an angular parameter in slope coordinates. -/
def refinedChosenSpectralMoment (b : ℕ) (s t : ℝ) : ℝ :=
  ∫ ξ, refinedDiffMultiplier t ξ^s * (refinedKernelDifference refinedChosenSpectrum b ξ)^2

theorem refinedChosenSpectralMoment_nonneg (b : ℕ) (s t : ℝ) :
    0 ≤ refinedChosenSpectralMoment b s t :=
  integral_nonneg fun _ => mul_nonneg (Real.rpow_nonneg (refinedDiffMultiplier_nonneg _ _) _) (sq_nonneg _)

private theorem refinedChosenDifference_continuous (b : ℕ) :
    Continuous (refinedKernelDifference refinedChosenSpectrum b) :=
  (refinedChosenSpectrum.continuous.comp (continuous_id.div_const _)).sub
    (refinedChosenSpectrum.continuous.comp (continuous_id.div_const _))

theorem refinedChosenSpectralMoment_measurable (b : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Measurable (refinedChosenSpectralMoment b s) := by
  have h : Measurable (fun p : ℝ × ℝ => refinedDiffMultiplier p.1 p.2^s *
      (refinedKernelDifference refinedChosenSpectrum b p.2)^2) :=
    ((Real.continuous_rpow_const hs).measurable.comp refinedDiffMultiplier_joint_measurable).mul
      ((refinedChosenDifference_continuous b).measurable.comp measurable_snd |>.pow_const 2)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem refinedChosenSpectralMoment_integrableOn (b : ℕ) {s : ℝ} (hs : 0 ≤ s) (a c : ℝ) :
    IntegrableOn (fun z => refinedChosenSpectralMoment b s (z/(1-z))) (Ioc a c) := by
  let D := refinedKernelDifference refinedChosenSpectrum b
  have hD : Integrable D := by
    have hs' (j : ℕ) : Integrable (fun ξ => refinedChosenSpectrum (ξ/(4:ℝ)^j)) := by
      simpa only [div_eq_inv_mul] using refinedChosenSpectrum.integrable.comp_mul_left'
        (inv_ne_zero (by positivity : (4:ℝ)^j ≠ 0))
    exact (hs' (b+1)).sub (hs' b)
  have hD₂ : Integrable (fun ξ => D ξ^2) :=
    hD.mul_bdd (refinedChosenDifference_continuous b).aestronglyMeasurable
      (c := 2*‖refinedChosenSpectrum.toBoundedContinuousFunction‖)
      (Filter.Eventually.of_forall fun ξ => by
        change ‖refinedChosenSpectrum (ξ/(4:ℝ)^(b+1))-refinedChosenSpectrum (ξ/(4:ℝ)^b)‖ ≤ _
        have h := norm_sub_le (refinedChosenSpectrum (ξ/(4:ℝ)^(b+1))) (refinedChosenSpectrum (ξ/(4:ℝ)^b))
        have hM := refinedChosenSpectrum.toBoundedContinuousFunction.norm_coe_le_norm
        have h₁ : ‖refinedChosenSpectrum (ξ/(4:ℝ)^(b+1))‖ ≤ _ := hM _
        have h₂ : ‖refinedChosenSpectrum (ξ/(4:ℝ)^b)‖ ≤ _ := hM _
        exact h.trans (by linarith only [h₁,h₂]))
      |>.congr (Filter.Eventually.of_forall fun _ => (pow_two _).symm)
  apply (integrable_const (μ := volume.restrict (Ioc a c)) (∫ ξ, D ξ^2)).mono'
    ((refinedChosenSpectralMoment_measurable b hs).comp
      (measurable_id.div (measurable_const.sub measurable_id))).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => by
    change ‖refinedChosenSpectralMoment b s (z/(1-z))‖ ≤ _
    rw [Real.norm_of_nonneg (refinedChosenSpectralMoment_nonneg _ _ _)]
    apply integral_mono_ae (refinedChosenSpectrum_moment_integrable b _ s hs) hD₂
    exact Filter.Eventually.of_forall fun ξ =>
      mul_le_of_le_one_left (sq_nonneg _) (Real.rpow_le_one (refinedDiffMultiplier_nonneg _ _)
        (refinedDiffMultiplier_le_one _ _) hs)

set_option maxHeartbeats 900000 in
/-- Eq. (5) for the concrete profile and exponent 5/2, on any angular window in `[0,1/2]`. -/
theorem refinedChosenSpectralMoment_five_halves (b : ℕ) {a c : ℝ}
    (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ 1/2) :
    let K := 2*Real.pi^2*(∫ y, y^2*refinedChosenProfile y)
    (∫ z in Ioc a c, refinedChosenSpectralMoment b (5/2) (z/(1-z))) ≤
      (32000*K^2)*(4*(847/2500:ℝ)^2)^b := by
  let B : ℕ → ℝ := fun n => 4^n
  let τ : ℝ := 4*(847/2500)^2
  let K := 2*Real.pi^2*(∫ y, y^2*refinedChosenProfile y)
  let D := refinedKernelDifference refinedChosenSpectrum b
  let A := fun z ξ => refinedDiffMultiplier (z/(1-z)) ξ^(5/2:ℝ)
  let F := fun ξ => ∫ z in Ioc a c, A z ξ
  let G := fun n ξ => F ξ*(ξ/B n)^4
  have hB (n : ℕ) : 0 < B n := by dsimp [B]; positivity
  have hBstep (n : ℕ) : B (n+1) = 4*B n := by simp [B,pow_succ,mul_comm]
  have hBmono (n : ℕ) : B n ≤ B (n+1) := by rw [hBstep]; linarith [hB n]
  have hA₀ (z ξ : ℝ) : 0 ≤ A z ξ := Real.rpow_nonneg (refinedDiffMultiplier_nonneg _ _) _
  have hA₁ (z ξ : ℝ) : A z ξ ≤ 1 :=
    Real.rpow_le_one (refinedDiffMultiplier_nonneg _ _) (refinedDiffMultiplier_le_one _ _) (by norm_num)
  have hParam : Measurable (fun p : ℝ × ℝ => (p.1/(1-p.1),p.2)) :=
    (measurable_fst.div ((measurable_const (a := (1:ℝ))).sub measurable_fst)).prodMk measurable_snd
  have hAM : Measurable (fun p : ℝ × ℝ => A p.1 p.2) := by
    let f : ℝ × ℝ → ℝ := fun p => refinedDiffMultiplier p.1 p.2
    let q : ℝ → ℝ := fun x => x^(5/2:ℝ)
    change Measurable (q ∘ f ∘ fun p : ℝ × ℝ => (p.1/(1-p.1),p.2))
    have hQ : Measurable q := (Real.continuous_rpow_const (show (0:ℝ) ≤ 5/2 by norm_num)).measurable
    have hR : Measurable f := refinedDiffMultiplier_joint_measurable
    exact hQ.comp (hR.comp hParam)
  have hF₀ (ξ : ℝ) : 0 ≤ F ξ := integral_nonneg fun _ => hA₀ _ ξ
  have hF₁ (ξ : ℝ) : F ξ ≤ 1 := by
    calc
      _ ≤ (∫ z in Ioc a c, (1:ℝ)) := integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ => hA₀ _ ξ) (integrable_const _)
        (Filter.Eventually.of_forall fun _ => hA₁ _ ξ)
      _ ≤ _ := by
        simp [Real.volume_real_Ioc_of_le hac]
        linarith
  have hFM : Measurable F := (hAM.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have hG₀ (n : ℕ) (ξ : ℝ) : 0 ≤ G n ξ := mul_nonneg (hF₀ _) (by positivity)
  have hGI (n : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ B n) :
      IntegrableOn (G n) (Ioc u v) := by
    refine (integrable_const (μ := volume.restrict (Ioc u v)) (1:ℝ)).mono'
      (hFM.mul ((measurable_id.div_const _).pow_const 4)).aestronglyMeasurable ?_
    apply (ae_restrict_mem measurableSet_Ioc).mono
    intro ξ hξ
    rw [Real.norm_of_nonneg (hG₀ _ _)]
    have hξ₀ : 0 ≤ ξ := hu.trans hξ.1.le
    have hle : ξ/B n ≤ 1 := (div_le_iff₀ (hB n)).mpr (by simpa using hξ.2.trans hv)
    have hpow : (ξ/B n)^4 ≤ 1 := by
      simpa using pow_le_pow_left₀ (div_nonneg hξ₀ (hB n).le) hle 4
    exact (mul_le_of_le_one_left (by positivity) (hF₁ ξ)).trans hpow
  have hsum (n : ℕ) : (∫ ξ in Ioc 0 (B n), G n ξ) ≤ 16000*τ^n := by
    induction n with
    | zero =>
      norm_num [B]
      calc
        _ ≤ ∫ ξ in Ioc (0:ℝ) 1, (1:ℝ) := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall (hG₀ 0))
            (integrable_const _)
          apply (ae_restrict_mem measurableSet_Ioc).mono
          intro ξ hξ
          have hpow := pow_le_pow_left₀ hξ.1.le hξ.2 4
          simpa [G,B] using (mul_le_of_le_one_left (by positivity : 0 ≤ ξ^4) (hF₁ ξ)).trans
            (by simpa using hpow)
        _ ≤ _ := by simp
    | succ n ih =>
      have h₁ := hGI (n+1) (u := 0) (v := B n) le_rfl (hBmono n)
      have h₂ := hGI (n+1) (u := B n) (v := B (n+1)) (hB n).le le_rfl
      have hDisj : Disjoint (Ioc 0 (B n)) (Ioc (B n) (B (n+1))) :=
        disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂.1
      rw [← Ioc_union_Ioc_eq_Ioc (hB n).le (hBmono n),
        setIntegral_union hDisj measurableSet_Ioc h₁ h₂]
      have hScale (ξ : ℝ) : G (n+1) ξ = (1/256:ℝ)*G n ξ := by
        dsimp only [G]
        rw [hBstep,show ξ/(4*B n)=(1/4)*(ξ/B n) by ring,mul_pow]
        ring
      have hFirst : (∫ ξ in Ioc 0 (B n), G (n+1) ξ) ≤ (16000/256:ℝ)*τ^n := by
        simp_rw [hScale]
        rw [integral_const_mul]
        calc
          _ ≤ (1/256:ℝ)*(16000*τ^n) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = _ := by ring
      have hFI : IntegrableOn F (Ioc (B n) (B (n+1))) :=
        (integrable_const (μ := volume.restrict (Ioc (B n) (B (n+1)))) (1:ℝ)).mono'
          hFM.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ => by simpa [Real.norm_of_nonneg (hF₀ ξ)] using hF₁ ξ)
      have hSecond : (∫ ξ in Ioc (B n) (B (n+1)), G (n+1) ξ) ≤ 6400*τ^n := by
        refine (integral_mono_ae h₂ hFI ((ae_restrict_mem measurableSet_Ioc).mono ?_)).trans
          (refinedDiffMultiplier_positive_shell_power n ha hac hc)
        intro ξ hξ
        have hle : ξ/B (n+1) ≤ 1 := (div_le_iff₀ (hB (n+1))).mpr (by simpa using hξ.2)
        have h := pow_le_pow_left₀ (div_nonneg ((hB n).le.trans hξ.1.le) (hB (n+1)).le) hle 4
        simpa [G] using mul_le_of_le_one_right (hF₀ ξ) (by simpa using h)
      calc
        _ ≤ (16000/256:ℝ)*τ^n+6400*τ^n := add_le_add hFirst hSecond
        _ = (16000/256+6400)*τ^n := by ring
        _ ≤ _ := by
          rw [pow_succ]
          have ht : (16000/256+6400:ℝ) ≤ 16000*τ := by norm_num [τ]
          simpa only [mul_assoc,mul_left_comm,mul_comm] using
            mul_le_mul_of_nonneg_right ht (by dsimp [τ]; positivity : 0 ≤ τ^n)
  have hEven (ξ : ℝ) : F (-ξ)*D (-ξ)^2 = F ξ*D ξ^2 := by
    have ha' (z : ℝ) : A z (-ξ) = A z ξ := by
      dsimp only [A]
      rw [refinedDiffMultiplier_even]
    have hd : D (-ξ) = D ξ := by
      dsimp only [D,refinedKernelDifference]
      rw [neg_div,neg_div,refinedChosenSpectrum_even _,refinedChosenSpectrum_even _]
    simp only [F,ha',hd]
  have hD (ξ : ℝ) : D ξ^2 ≤ K^2*(ξ/B b)^4 := by
    have h := refinedChosenDifference_quadratic b ξ
    have hh : D ξ^2 ≤ (K*(ξ/B b)^2)^2 := pow_le_pow_left₀ h.1 h.2 2
    simpa only [mul_pow,← pow_mul,show 2*2=4 by decide] using hh
  have hI : Integrable (fun ξ => F ξ*D ξ^2) := by
    let I := Icc (-(B b)) (B b)
    let C := (2*‖refinedChosenSpectrum.toBoundedContinuousFunction‖)^2
    have hz : IntegrableOn (fun _ : ℝ => C) I volume := integrable_const _
    have hC : Integrable (I.indicator (fun _ : ℝ => C)) volume := hz.integrable_indicator measurableSet_Icc
    refine hC.mono' (hFM.mul ((refinedChosenDifference_continuous b).measurable.pow_const 2)).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun ξ => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (hF₀ ξ) (sq_nonneg _))]
    by_cases hξ : ξ ∈ I
    · simp only [Set.indicator_of_mem hξ]
      apply (mul_le_of_le_one_left (sq_nonneg _) (hF₁ ξ)).trans
      have hM := refinedChosenSpectrum.toBoundedContinuousFunction.norm_coe_le_norm
      have hNorm : |D ξ| ≤ 2*‖refinedChosenSpectrum.toBoundedContinuousFunction‖ :=
        (norm_sub_le (refinedChosenSpectrum (ξ/(4:ℝ)^(b+1))) (refinedChosenSpectrum (ξ/(4:ℝ)^b))).trans
          (by
            have h₁ : ‖refinedChosenSpectrum (ξ/(4:ℝ)^(b+1))‖ ≤ _ := hM _
            have h₂ : ‖refinedChosenSpectrum (ξ/(4:ℝ)^b)‖ ≤ _ := hM _
            linarith only [h₁,h₂])
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hNorm 2
    · simp only [Set.indicator_of_notMem hξ]
      have hh : B b < |ξ| := lt_of_not_ge (fun h => hξ ((abs_le.mp h)))
      have hd := refinedChosenDifference_off b (ξ := ξ) (by linarith only [hB b,hh])
      simp [D,hd]
  have hProd : Integrable (fun p : ℝ × ℝ => A p.1 p.2 * D p.2^2)
      ((volume.restrict (Ioc a c)).prod volume) := by
    let L : ℝ × ℝ → ℝ := fun p => A p.1 p.2 * D p.2^2
    have hLM : Measurable L := hAM.mul
      ((refinedChosenDifference_continuous b).measurable.comp measurable_snd |>.pow_const 2)
    change Integrable L _
    apply (integrable_prod_iff' hLM.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun ξ => ?_, ?_⟩
    · have hm : Measurable (fun z : ℝ => L (z,ξ)) :=
        hLM.comp (measurable_id.prodMk measurable_const)
      refine (integrable_const (μ := volume.restrict (Ioc a c)) (D ξ^2)).mono'
        hm.aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun z => by
        change ‖A z ξ*D ξ^2‖ ≤ _
        rw [Real.norm_of_nonneg (mul_nonneg (hA₀ _ _) (sq_nonneg _))]
        exact mul_le_of_le_one_left (sq_nonneg _) (hA₁ _ _)
    · have hNorm (p : ℝ × ℝ) : ‖L p‖ = A p.1 p.2*D p.2^2 :=
        Real.norm_of_nonneg (mul_nonneg (hA₀ _ _) (sq_nonneg _))
      simp_rw [hNorm,integral_mul_const]
      exact hI
  have he : (∫ z in Ioc a c, refinedChosenSpectralMoment b (5/2) (z/(1-z))) =
      ∫ ξ, F ξ*D ξ^2 := by
    change (∫ z in Ioc a c, ∫ ξ, A z ξ*D ξ^2) = _
    rw [integral_integral_swap hProd]
    simp only [integral_mul_const,F]
  have hAbs : (∫ ξ, F ξ*D ξ^2) = 2*∫ ξ in Ioi 0, F ξ*D ξ^2 := by
    let f : ℝ → ℝ := fun ξ => F ξ*D ξ^2
    have hh : (fun ξ => f ξ) = (fun ξ => f (|ξ|)) := by
      funext ξ
      rcases le_total 0 ξ with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h]; exact (hEven ξ).symm
    change (∫ ξ, f ξ) = 2*(∫ ξ in Ioi 0, f ξ)
    calc
      _ = ∫ ξ, f (|ξ|) := congrArg (fun g : ℝ → ℝ => ∫ ξ, g ξ) hh
      _ = _ := integral_comp_abs (f := f)
  rw [he,hAbs]
  have hCut : (∫ ξ in Ioi 0, F ξ*D ξ^2) = ∫ ξ in Ioc 0 (B b), F ξ*D ξ^2 := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (hB b).le]
    apply integral_union_eq_left_of_forall measurableSet_Ioi
    intro ξ hξ
    have hd := refinedChosenDifference_off b (ξ := ξ)
      (by rw [abs_of_pos ((hB b).trans hξ)]; linarith only [hB b,show B b < ξ from hξ])
    simp [D,hd]
  rw [hCut]
  have hBound : (∫ ξ in Ioc 0 (B b), F ξ*D ξ^2) ≤ K^2*(16000*τ^b) := by
    calc
      _ ≤ ∫ ξ in Ioc 0 (B b), K^2*G b ξ := by
        apply integral_mono_ae hI.integrableOn ((hGI b le_rfl le_rfl).const_mul _)
        exact Filter.Eventually.of_forall fun ξ => by
          have h := mul_le_mul_of_nonneg_left (hD ξ) (hF₀ ξ)
          simpa only [G,mul_left_comm] using h
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hsum b) (sq_nonneg _)
  change _ ≤ (32000*K^2)*τ^b
  calc
    _ ≤ 2*(K^2*(16000*τ^b)) := mul_le_mul_of_nonneg_left hBound (by norm_num)
    _ = _ := by ring

end Favard
