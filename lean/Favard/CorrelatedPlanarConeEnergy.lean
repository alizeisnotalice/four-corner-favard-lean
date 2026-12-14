import Favard.CorrelatedPlanarMultiplier

noncomputable section
open MeasureTheory Set Finset
namespace Favard.CorrelatedPlanar

set_option maxHeartbeats 450000
set_option linter.unusedSimpArgs false

theorem continuous_frequencyEnergy (e : Bool) (p : Law) (n : ℕ) :
    Continuous (Function.uncurry (frequencyEnergy e p n)) := by
  let P (w : ℝ × ℝ) := (w.1*w.2, (1-w.1)*w.2)
  have hP : Continuous P :=
    (continuous_fst.mul continuous_snd).prodMk ((continuous_const.sub continuous_fst).mul continuous_snd)
  have ht (n : ℕ) : Continuous (Function.uncurry (projection p n)) := by
    have h := (continuous_Fourier_uncurry n (fun w => (wordWeight p n w : ℂ))).comp hP
    exact h
  have hg (axis : Bool) (n : ℕ) :
      Continuous (fun w : ℝ × ℝ => gradient axis p n (P w).1 (P w).2) := by
    have h := (continuous_Fourier_uncurry n
      (fun w => (wordWeight p n w : ℂ)*phaseRate (center axis n w))).comp hP
    exact h
  have hs (n : ℕ) : Continuous (fun w : ℝ × ℝ => tentSymbol n w.2) := by
    unfold tentSymbol
    exact (Complex.continuous_ofReal.comp
      (Real.continuous_sinc.comp ((continuous_snd.div_const _).const_mul _))).pow _
  have ha (a : ℝ) : Continuous (fourierAtom a) := by
    unfold fourierAtom phaseRate
    fun_prop
  have hl (c : Digit → ℝ) :
      Continuous (fun w : ℝ × ℝ => letterProjection c w.1 (invScale n*w.2)) := by
    unfold letterProjection letter
    apply continuous_finsetSum
    intro d _
    exact ((ha _).comp (continuous_fst.mul (continuous_snd.const_mul _)) |>.const_mul _).mul
      ((ha _).comp ((continuous_const.sub continuous_fst).mul (continuous_snd.const_mul _)))
  have hlg (c : Digit → ℝ) :
      Continuous (fun w : ℝ × ℝ => letterAngleGrad c w.1 (invScale n*w.2)) := by
    unfold letterAngleGrad
    apply continuous_finsetSum
    intro d _
    have h1 := (ha (digitPosition false d)).comp
      ((continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)).mul (continuous_snd.const_mul (invScale n)))
    have h2 := (ha (digitPosition true d)).comp
      (((continuous_const (y := (1:ℝ))).sub (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))).mul
        (continuous_snd.const_mul (invScale n)))
    have h3 := Complex.continuous_ofReal.comp
      ((continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ)).const_mul (invScale n))
    exact ((h3.mul_const _).mul (h1.mul h2)).const_mul _
  cases e
  · change Continuous (fun w : ℝ × ℝ => ‖projection p (n+1) w.1 w.2 * tentSymbol (n+1) w.2 -
      projection p n w.1 w.2 * tentSymbol n w.2‖^2)
    exact ((((ht (n+1)).mul (hs (n+1))).sub ((ht n).mul (hs n))).norm).pow _
  · change Continuous (fun w : ℝ × ℝ => ‖projectedGrad p n w.1 w.2‖^2)
    unfold projectedGrad angleGrad multiplier multiplierGrad
    have hA := (Complex.continuous_ofReal.comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))).mul
      ((hg false n).sub (hg true n))
    have hB := ((hs (n+1)).mul (hl (p n))).sub (hs n)
    have hD := (hs (n+1)).mul (hlg (p n))
    exact ((hA.mul hB).add ((ht n).mul hD)).norm.pow _

theorem jetEnergy_point_le {p : Law} (hp : Probability p) (n : ℕ) (x y : ℝ) :
    jetEnergy p n x y ≤ 1+2*(2*Real.pi)^2 := by
  have hF : ‖transform p n x y‖ ≤ 1 := by
    unfold transform Fourier
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul,norm_fourierAtom,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (wordWeight_nonneg hp _ _),wordWeight_sum hp,le_refl]
  have hG (axis : Bool) : ‖gradient axis p n x y‖ ≤ 2*Real.pi := by
    unfold gradient Fourier
    refine (norm_sum_le _ _).trans ?_
    calc
      _ = ∑ w, wordWeight p n w*((2*Real.pi)*|center axis n w|) := by
        simp only [norm_mul,norm_fourierAtom,mul_one,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (wordWeight_nonneg hp _ _),norm_phaseRate]
      _ ≤ ∑ w, wordWeight p n w*(2*Real.pi) := by
        refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (wordWeight_nonneg hp _ _)
        exact mul_le_of_le_one_right (by positivity) (center_abs_le _ _ _)
      _ = _ := by rw [← sum_mul,wordWeight_sum hp,one_mul]
  have hf' := pow_le_pow_left₀ (norm_nonneg _) hF 2
  have hg₀ := pow_le_pow_left₀ (norm_nonneg _) (hG false) 2
  have hg₁ := pow_le_pow_left₀ (norm_nonneg _) (hG true) 2
  unfold jetEnergy
  linarith only [hf',hg₀,hg₁]

def orient (neg : Bool) (s : ℝ) : ℝ := if neg then -s else s

theorem orient_abs (neg : Bool) {s : ℝ} (hs : 0 ≤ s) :
    |orient neg s| = s := by cases neg <;> simp [orient,abs_of_nonneg hs]

def coneConstant : ℝ := (2+4*(2*Real.pi)^2)*(64*(1+2*(2*Real.pi)^2))

theorem coneConstant_pos : 0 < coneConstant := by unfold coneConstant; positivity

private theorem real_inner_continuous {G : ℝ → ℝ → ℝ} (hG : Continuous G.uncurry)
    (u v : ℝ) : Continuous (fun x => ∫ y in u..v, G x y) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG u v

theorem jetEnergy_cone {p : Law} (hp : Probability p) {j n : ℕ} (hjn : j ≤ n)
    {a b R : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hR : 0 < R)
    (hS : (4:ℝ)^j ≤ 4*R) (neg : Bool) :
    (∫ z in a..b, ∫ s in R..2*R, jetEnergy p n (z*orient neg s) ((1-z)*orient neg s)) ≤
      coneConstant*R*collision p j := by
  let G (u v : ℝ) := jetEnergy p n (orient neg u) (orient neg v)
  have ho : Continuous (orient neg) := by cases neg; exact continuous_id; exact continuous_neg
  have hG : Continuous G.uncurry := by
    let M (w : ℝ × ℝ) := (orient neg w.1, orient neg w.2)
    have hM : Continuous M := (ho.comp continuous_fst).prodMk (ho.comp continuous_snd)
    have h := (jetEnergy_continuous p n).comp hM
    exact h
  have hpG (u v : ℝ) : 0 ≤ G u v := jetEnergy_nonneg _ _ _ _
  have h := cone_integral_le (G := G) hG hpG ha hab hb hR
  have he (z s : ℝ) : G (z*s) ((1-z)*s) = jetEnergy p n (z*orient neg s) ((1-z)*orient neg s) := by
    cases neg <;> simp [G,orient,neg_mul,mul_neg]
  rw [show (fun z => ∫ s in R..2*R, G (z*s) ((1-z)*s)) =
    (fun z => ∫ s in R..2*R, jetEnergy p n (z*orient neg s) ((1-z)*orient neg s)) by
      funext z; simp_rw [he z]] at h
  refine h.trans ?_
  have hrect := jetEnergy_rectangle hp hjn hS (-2*R) (-2*R)
  rw [show -2*R+4*R = 2*R by ring] at hrect
  have hin : (∫ u in (0:ℝ)..2*R, ∫ v in -2*R..2*R, G u v) ≤
      ∫ u in -2*R..2*R, ∫ v in -2*R..2*R, G u v := by
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
      (Filter.Eventually.of_forall fun u => intervalIntegral.integral_nonneg_of_forall
        (by linarith) (hpG u)) ((real_inner_continuous hG _ _).intervalIntegrable _ _)
  have hir : (∫ u in -2*R..2*R, ∫ v in -2*R..2*R, G u v) =
      ∫ u in -2*R..2*R, ∫ v in -2*R..2*R, jetEnergy p n u v := by
    cases neg
    · rfl
    · change (∫ u in -2*R..2*R, ∫ v in -2*R..2*R, jetEnergy p n (-u) (-v)) = _
      have hv (u : ℝ) :
          (∫ v in -2*R..2*R, jetEnergy p n (-u) (-v)) =
            ∫ v in -2*R..2*R, jetEnergy p n (-u) v := by
        simpa only [neg_mul,neg_neg] using
          (intervalIntegral.integral_comp_neg (a := -2*R) (b := 2*R) (f := jetEnergy p n (-u)))
      simp_rw [hv]
      simpa only [neg_mul,neg_neg] using
        (intervalIntegral.integral_comp_neg (a := -2*R) (b := 2*R)
          (f := fun u => ∫ v in -2*R..2*R, jetEnergy p n u v))
  refine (mul_le_mul_of_nonneg_left (hin.trans (hir.trans_le hrect)) (inv_nonneg.mpr hR.le)).trans_eq ?_
  unfold coneConstant
  field_simp
  ring

private theorem integral_rectangle_mono_real {F H : ℝ → ℝ → ℝ}
    (hF : Continuous F.uncurry) (hH : Continuous H.uncurry) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (h : ∀ z ∈ Icc a b, ∀ s ∈ Icc c d, F z s ≤ H z s) :
    (∫ z in a..b, ∫ s in c..d, F z s) ≤ ∫ z in a..b, ∫ s in c..d, H z s := by
  apply intervalIntegral.integral_mono_on hab
    ((real_inner_continuous hF c d).intervalIntegrable a b)
    ((real_inner_continuous hH c d).intervalIntegrable a b)
  intro z hz
  have hx : Continuous (fun s : ℝ => (z,s)) := continuous_const.prodMk continuous_id
  have hf := hF.comp hx
  have hh := hH.comp hx
  exact intervalIntegral.integral_mono_on hcd (hf.intervalIntegrable c d)
    (hh.intervalIntegrable c d) (h z hz)

theorem energy_cone_weighted {p : Law} (hp : Probability p) {j n : ℕ} (hjn : j ≤ n)
    {a b R r : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hR : 1 ≤ R)
    (hS : (4:ℝ)^j ≤ 4*R) (hr : 0 ≤ r) (neg e : Bool)
    (hle : ∀ s ∈ Icc R (2*R), ∀ z ∈ Icc a b,
      ‖multiplier p n z (orient neg s)‖ ≤ gainConstant*r ∧
      ‖multiplierGrad p n z (orient neg s)‖ ≤ gainConstant*max 1 |orient neg s| * r) :
    (∫ z in a..b, ∫ s in R..2*R, frequencyEnergy e p n z (orient neg s)) ≤
      (12*gainConstant^2*coneConstant)*R^(1+freqOrder e)*r^2*collision p j := by
  have hR₀ : 0 < R := by linarith
  have hR₂ : R ≤ 2*R := by linarith
  let W := 12*gainConstant^2*R^freqOrder e*r^2
  let F (z s : ℝ) := frequencyEnergy e p n z (orient neg s)
  let H (z s : ℝ) := jetEnergy p n (z*orient neg s) ((1-z)*orient neg s)
  have hc (f : ℝ → ℝ → ℝ) (h : Continuous f.uncurry) :
      Continuous (fun w : ℝ × ℝ => f w.1 (orient neg w.2)) := by
    have ho : Continuous (orient neg) := by cases neg; exact continuous_id; exact continuous_neg
    exact h.comp (continuous_fst.prodMk (ho.comp continuous_snd))
  have hF : Continuous F.uncurry := hc (frequencyEnergy e p n) (continuous_frequencyEnergy e p n)
  let G (z s : ℝ) := jetEnergy p n (z*s) ((1-z)*s)
  have hG : Continuous G.uncurry := by
    let P (w : ℝ × ℝ) := (w.1*w.2, (1-w.1)*w.2)
    have hP : Continuous P :=
      (continuous_fst.mul continuous_snd).prodMk ((continuous_const.sub continuous_fst).mul continuous_snd)
    have h := (jetEnergy_continuous p n).comp hP
    exact h
  have hH : Continuous H.uncurry := hc G hG
  have hW : 0 ≤ W := by dsimp [W]; positivity
  let U (z s : ℝ) := W * H z s
  have hU : Continuous U.uncurry := hH.const_mul W
  have hpoint (z : ℝ) (hz : z ∈ Icc a b) (s : ℝ) (hs : s ∈ Icc R (2*R)) : F z s ≤ U z s := by
    obtain ⟨hM,hD⟩ := hle s hs z hz
    have hs₁ : 1 ≤ s := hR.trans hs.1
    have h := frequencyEnergy_le hr hM hD e
    rw [orient_abs neg (by linarith), max_eq_right hs₁] at h
    change F z s ≤ 3*gainConstant^2*s^freqOrder e*r^2*H z s at h
    have hH₀ : 0 ≤ H z s := jetEnergy_nonneg p n _ _
    have hRHS : 3*gainConstant^2*s^freqOrder e*r^2 ≤ W := by
      have hs' := pow_le_pow_left₀ (by linarith : 0 ≤ s) hs.2 (freqOrder e)
      dsimp [W]
      cases e
      · norm_num [freqOrder]
        nlinarith only [show 0 ≤ gainConstant^2*r^2 by positivity]
      · norm_num [freqOrder,mul_pow] at hs' ⊢
        nlinarith only [mul_le_mul_of_nonneg_left hs'
          (show 0 ≤ 3*gainConstant^2*r^2 by positivity)]
    exact h.trans (mul_le_mul_of_nonneg_right hRHS hH₀)
  have hbnd := integral_rectangle_mono_real hF hU hab hR₂ hpoint
  have hEq (z : ℝ) : (∫ s in R..2*R, U z s) = W * ∫ s in R..2*R, H z s :=
    intervalIntegral.integral_const_mul W (H z)
  simp_rw [hEq] at hbnd
  rw [intervalIntegral.integral_const_mul] at hbnd
  have hcone := jetEnergy_cone hp hjn ha hab hb hR₀ hS neg
  have hmul := mul_le_mul_of_nonneg_left hcone hW
  calc
    _ ≤ W * ∫ z in a..b, ∫ s in R..2*R, H z s := hbnd
    _ ≤ W*(coneConstant*R*collision p j) := hmul
    _ = _ := by dsimp [W]; rw [pow_add,pow_one]; ring

end Favard.CorrelatedPlanar
