import Favard.SymbolEnergy
import Mathlib.MeasureTheory.Integral.Prod

/-! Continuous-angle product estimates for the relative increments. On the
positive band the variable u=zs has Jacobian 1/s. This avoids differentiating
unit-interval maxima of the digit polynomial. -/

noncomputable section
open MeasureTheory Set Filter
namespace Favard

private theorem rect_integrable {F : ℝ → ℝ → ℝ} (hF : Continuous F.uncurry)
    (a b c d : ℝ) : IntegrableOn F.uncurry (uIoc a b ×ˢ uIoc c d) := by
  refine (hF.continuousOn.integrableOn_compact ((isCompact_uIcc (a := a) (b := b)).prod (isCompact_uIcc (a := c) (b := d)))).mono_set ?_
  exact Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc

private theorem int_inside {F : ℝ → ℝ → ℝ} (hF : Continuous F.uncurry)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    IntervalIntegrable (fun x => ∫ y in c..d, F x y) volume a b := by
  have h := rect_integrable hF a b c d
  rw [uIoc_of_le hab, uIoc_of_le hcd, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  simp only [intervalIntegral.integral_of_le hcd, intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact h.integral_prod_left

/-- A subinterval of the normalized slope band contributes at most the
product of two ordinary one-dimensional energies divided by R. -/
theorem relative_fourier_change_variables {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf₀ : ∀ t, 0 ≤ f t) (hg₀ : ∀ t, 0 ≤ g t)
    {R a b : ℝ} (hR : 0 < R) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ z in a..b, ∫ s in R..2*R, f ((1-z)*s)*g (z*s)) ≤
      R⁻¹ * (∫ t in -2*R..2*R, f t) * (∫ t in (0:ℝ)..2*R, g t) := by
  have hR₂ : R ≤ 2*R := by linarith
  have h₀₂ : 0 ≤ 2*R := by linarith
  have hc₁ : Continuous (Function.uncurry (fun (z s : ℝ) => f ((1-z)*s)*g (z*s))) :=
    (hf.comp ((continuous_const.sub continuous_fst).mul continuous_snd)).mul
      (hg.comp (continuous_fst.mul continuous_snd))
  have hc₂ : Continuous (Function.uncurry (fun (s u : ℝ) => f (s-u)*g u)) :=
    (hf.comp (continuous_fst.sub continuous_snd)).mul (hg.comp continuous_snd)
  have hc₁' : Continuous (Function.uncurry (fun (s z : ℝ) => f ((1-z)*s)*g (z*s))) :=
    (hf.comp ((continuous_const.sub continuous_snd).mul continuous_fst)).mul
      (hg.comp (continuous_snd.mul continuous_fst))
  have hside (s : ℝ) (hs : s ∈ Icc R (2*R)) :
      (∫ z in a..b, f ((1-z)*s)*g (z*s)) ≤ R⁻¹ * ∫ u in (0:ℝ)..2*R, f (s-u)*g u := by
    have hs' := hR.trans_le hs.1
    have he : (∫ z in a..b, f ((1-z)*s)*g (z*s)) = s⁻¹ * ∫ u in a*s..b*s, f (s-u)*g u := by
      have hh := intervalIntegral.integral_comp_mul_right (a := a) (b := b)
        (fun u => f (s-u)*g u) hs'.ne'
      simpa only [sub_mul,one_mul,smul_eq_mul] using hh
    rw [he]
    have hpos : 0 ≤ ∫ u in a*s..b*s, f (s-u)*g u := intervalIntegral.integral_nonneg_of_forall
      (mul_le_mul_of_nonneg_right hab hs'.le) (fun u => mul_nonneg (hf₀ _) (hg₀ _))
    apply mul_le_mul (inv_anti₀ hR hs.1) _ hpos (inv_nonneg.mpr hR.le)
    apply intervalIntegral.integral_mono_interval (mul_nonneg ha hs'.le)
      (mul_le_mul_of_nonneg_right hab hs'.le) ((mul_le_of_le_one_left hs'.le hb).trans hs.2)
      (Eventually.of_forall fun u => mul_nonneg (hf₀ _) (hg₀ _))
    exact ((hf.comp (continuous_const.sub continuous_id)).mul hg).intervalIntegrable _ _
  rw [intervalIntegral_intervalIntegral_swap (rect_integrable hc₁ a b R (2*R))]
  refine (intervalIntegral.integral_mono_on hR₂ (int_inside hc₁' hR₂ hab)
    ((int_inside hc₂ hR₂ h₀₂).const_mul _) hside).trans ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral_intervalIntegral_swap (rect_integrable hc₂ R (2*R) 0 (2*R))]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hR.le)
  rw [← intervalIntegral.integral_const_mul]
  have hc₂' : Continuous (Function.uncurry (fun (u s : ℝ) => f (s-u)*g u)) :=
    (hf.comp (continuous_snd.sub continuous_fst)).mul (hg.comp continuous_fst)
  apply intervalIntegral.integral_mono_on h₀₂ (int_inside hc₂' h₀₂ hR₂)
    ((hg.intervalIntegrable _ _).const_mul _)
  intro u hu
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_sub_right]
  apply mul_le_mul_of_nonneg_right _ (hg₀ _)
  exact intervalIntegral.integral_mono_interval (by linarith [hu.2]) (by linarith)
    (by linarith [hu.1]) (Eventually.of_forall hf₀) (hf.intervalIntegrable _ _)

/-- The derivative of the new digit multiplier costs the last spatial scale. -/
theorem digitStepFactor_derivative (k : ℕ) (x : ℝ) :
    ∃ d : ℝ, HasDerivAt (digitStepFactor k) d x ∧ |d| ≤ 6*Real.pi*kernelScale (k+1) := by
  let c := 3*Real.pi*kernelScale (k+1)
  have hc : 0 ≤ c := by dsimp [c]; have := kernelScale_pos (k+1); positivity
  have he : digitStepFactor k = fun y => Real.cos (c*y)^2 := by
    funext y
    unfold digitStepFactor
    congr 2
    dsimp [c,kernelScale]
    rw [div_pow,one_pow]
    ring
  have h := ((Real.hasDerivAt_cos (c*x)).comp x ((hasDerivAt_id x).const_mul c)).pow 2
  rw [he]
  refine ⟨_,h,?_⟩
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Function.comp_apply, mul_one]
  rw [abs_mul, abs_mul,abs_mul,abs_neg, abs_of_nonneg hc,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hcos := Real.abs_cos_le_one (c*x)
  have hsin := Real.abs_sin_le_one (c*x)
  have hprod := mul_le_mul hcos hsin (abs_nonneg _) zero_le_one
  have := mul_le_mul_of_nonneg_right hprod hc
  dsimp only [c] at *
  linarith only [this]

private theorem digitFourier_derivative_step (k : ℕ) (x : ℝ) :
    ‖deriv (digitFourier (k+1)) x‖ ≤ ‖deriv (digitFourier k) x‖ +
      6*Real.pi*kernelScale (k+1)*‖digitFourier k x‖ := by
  obtain ⟨d,hd,hbound⟩ := digitStepFactor_derivative k x
  have hk := (digitFourier_hasDerivAt k x).differentiableAt.hasDerivAt
  have hprod := hk.fun_mul hd.ofReal_comp
  have he : digitFourier (k+1) = fun s => digitFourier k s * (digitStepFactor k s : ℂ) :=
    funext (digitFourier_succ_factor k)
  rw [he, hprod.deriv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real d, Real.norm_eq_abs]
  have h₁ := mul_le_of_le_one_right (norm_nonneg (deriv (digitFourier k) x)) (norm_digitStepFactor_le_one k x)
  have h₂ := mul_le_mul_of_nonneg_left hbound (norm_nonneg (digitFourier k x))
  linarith only [h₁,h₂]

/-- Truncation retains both integrated energies. The derivative loss is
summed over finer digits before squaring. -/
theorem digitFourier_derivative_truncate {j k : ℕ} (hjk : j ≤ k) (x : ℝ) :
    ‖deriv (digitFourier k) x‖ ≤ ‖deriv (digitFourier j) x‖ + 2*Real.pi*‖digitFourier j x‖ := by
  have h (b : ℕ) :
      ‖deriv (digitFourier (j+b)) x‖ ≤ ‖deriv (digitFourier j) x‖ +
        2*Real.pi*(kernelScale j-kernelScale (j+b))*‖digitFourier j x‖ := by
    induction b with
    | zero => simp
    | succ b ih =>
      have hb := digitFourier_derivative_step (j+b) x
      have hpc : 0 ≤ 6*Real.pi*kernelScale (j+b+1) := by have := kernelScale_pos (j+b+1); positivity
      have htr := mul_le_mul_of_nonneg_left (digitFourier_truncate (Nat.le_add_right j b) x) hpc
      rw [← Nat.add_assoc]
      rw [kernelScale_succ] at htr hb ⊢
      linarith only [hb,htr,ih]
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hjk
  refine (h b).trans ?_
  have hs : kernelScale j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hp := mul_le_mul_of_nonneg_left (show kernelScale j-kernelScale (j+b) ≤ 1 by
    linarith only [hs,kernelScale_pos (j+b)]) (show 0 ≤ 2*Real.pi*‖digitFourier j x‖ by positivity)
  linarith only [hp]

/-- Squared norm of either the digit Fourier polynomial or its first derivative. -/
def relativeDigitFactor (e : Bool) (k : ℕ) (x : ℝ) : ℝ :=
  if e then ‖deriv (digitFourier k) x‖^2 else ‖digitFourier k x‖^2

theorem relativeDigitFactor_continuous (e : Bool) (k : ℕ) : Continuous (relativeDigitFactor e k) := by
  cases e
  · exact (continuous_digitFourier k).norm.pow 2
  · exact (continuous_deriv_digitFourier k).norm.pow 2

theorem relativeDigitFactor_nonneg (e : Bool) (k : ℕ) (x : ℝ) : 0 ≤ relativeDigitFactor e k x := by
  cases e <;> exact sq_nonneg _

def relativeDigitConstant : ℝ := 2+8*(2*Real.pi)^2

theorem relativeDigitConstant_pos : 0 < relativeDigitConstant := by unfold relativeDigitConstant; positivity

theorem relativeDigitFactor_band (e : Bool) {j k : ℕ} (hjk : j ≤ k) {S : ℝ}
    (hS : (4:ℝ)^j ≤ S) (a : ℝ) :
    (∫ x in a..a+S, relativeDigitFactor e k x) ≤ relativeDigitConstant*S*(3/8:ℝ)^j := by
  have hs := (show (0:ℝ)<4^j by positivity).trans_le hS
  let B := 2*Real.pi
  have hener := digitFourier_band_energy j hS a
  have hpt (x : ℝ) : relativeDigitFactor e k x ≤
      2*‖deriv (digitFourier j) x‖^2+(1+2*B^2)*‖digitFourier j x‖^2 := by
    cases e
    · change ‖digitFourier k x‖^2 ≤ _
      have ht := pow_le_pow_left₀ (norm_nonneg _) (digitFourier_truncate hjk x) 2
      nlinarith only [ht,sq_nonneg ‖deriv (digitFourier j) x‖,sq_nonneg (B*‖digitFourier j x‖)]
    · change ‖deriv (digitFourier k) x‖^2 ≤ _
      have htr := pow_le_pow_left₀ (norm_nonneg _) (digitFourier_derivative_truncate hjk x) 2
      change _ ≤ (‖deriv (digitFourier j) x‖+B*‖digitFourier j x‖)^2 at htr
      nlinarith only [htr,sq_nonneg (‖deriv (digitFourier j) x‖-B*‖digitFourier j x‖),sq_nonneg ‖digitFourier j x‖]
  have hf := ((continuous_digitFourier j).norm.pow 2).intervalIntegrable (μ := volume) a (a+S)
  have hd := ((continuous_deriv_digitFourier j).norm.pow 2).intervalIntegrable (μ := volume) a (a+S)
  have h := intervalIntegral.integral_mono_on (by linarith : a ≤ a+S)
    ((relativeDigitFactor_continuous e k).intervalIntegrable _ _) ((hd.const_mul 2).add (hf.const_mul (1+2*B^2)))
    (fun x _ => hpt x)
  rw [intervalIntegral.integral_add (hd.const_mul 2) (hf.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  simp only [Pi.pow_apply] at h
  have h₁ := mul_le_mul_of_nonneg_left hener.1 (show 0 ≤ 1+2*B^2 by positivity)
  unfold relativeDigitConstant
  dsimp only [B] at *
  linarith only [h,hener.2,h₁]

/-- Relative-moments (6), the continuous angular product estimate. Both
Fourier factors may independently denote the function or its derivative. -/
theorem relative_digit_product_band (e e' : Bool) {q l : ℕ} (hql : q ≤ l)
    {a b R : ℝ} (hR : (4:ℝ)^q ≤ R) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ z in a..b, ∫ s in R..2*R, relativeDigitFactor e l ((1-z)*s)*relativeDigitFactor e' l (z*s)) ≤
      8*relativeDigitConstant^2 * R * (3/8:ℝ)^(2*q) := by
  have hR₀ := (show (0:ℝ)<4^q by positivity).trans_le hR
  have h := relative_fourier_change_variables (relativeDigitFactor_continuous e l)
    (relativeDigitFactor_continuous e' l) (relativeDigitFactor_nonneg e l)
    (relativeDigitFactor_nonneg e' l) hR₀ ha hab hb
  have hleft := relativeDigitFactor_band e hql (S := 4*R) (hR.trans (by linarith)) (-2*R)
  have hright := relativeDigitFactor_band e' hql (S := 2*R) (hR.trans (by linarith)) 0
  rw [show -2*R+4*R = 2*R by ring] at hleft
  rw [zero_add] at hright
  have hpos := relativeDigitConstant_pos
  have ht := mul_le_mul (mul_le_mul_of_nonneg_left hleft (inv_nonneg.mpr hR₀.le)) hright
    (intervalIntegral.integral_nonneg_of_forall (by linarith) (relativeDigitFactor_nonneg e' l))
    (by positivity)
  refine (h.trans ht).trans_eq ?_
  rw [Nat.mul_comm 2 q,pow_mul]
  field_simp
  ring

end Favard
