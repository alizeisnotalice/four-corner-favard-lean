import Favard.SignedSpectrumCutoff
import Favard.CubicSpectrumBand

/-! The central and endpoint parts of the frozen Fourier integral. -/
noncomputable section
open MeasureTheory Set Filter
namespace Favard

def signedLowMass (T : ℝ) (χ : ℝ → ℂ) : ℝ :=
  ∫ s in Icc (-signedFrequencyRadius T) (signedFrequencyRadius T), cubicWeight s*‖χ s‖

theorem signedLowMass_nonneg (T : ℝ) (χ : ℝ → ℂ) : 0 ≤ signedLowMass T χ :=
  integral_nonneg fun _ => mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _)

private theorem low_and_high {T C D : ℝ} (hT : 1 ≤ T) (hC : 0 ≤ C) (hD : 0 ≤ D)
    {F χ : ℝ → ℂ} (hχ : Continuous χ)
    (hlo : ∀ s, |s| ≤ signedFrequencyRadius T → ‖F s‖ ≤ D*(cubicWeight s*‖χ s‖))
    (hhi : ∀ s, signedFrequencyRadius T < |s| → ‖F s‖ ≤ C*(T/(signedMollifierRadius T*|s|))^160) :
    ‖∫ s, F s‖ ≤ D*signedLowMass T χ+2*C*T⁻¹/159 := by
  have hT₀ : 0 < T := by linarith
  by_cases hi : Integrable F
  · let I := Icc (-signedFrequencyRadius T) (signedFrequencyRadius T)
    have hc := (continuous_cubicWeight.mul hχ.norm).integrableOn_Icc (μ := volume) (a := -signedFrequencyRadius T) (b := signedFrequencyRadius T)
    have hl := integral_mono_of_nonneg (μ := volume.restrict I) (ae_of_all _ fun s => norm_nonneg (F s))
      (hc.const_mul D) (ae_restrict_of_forall_mem measurableSet_Icc (fun s hs => hlo s (abs_le.mpr hs)))
    rw [integral_const_mul] at hl
    have hh := signed_high_frequency_tail hT hC hi.norm.integrableOn hhi
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_add_compl (s := I) measurableSet_Icc hi.norm]
    exact add_le_add hl hh
  · rw [integral_undef hi,norm_zero]
    exact add_nonneg (mul_nonneg hD (signedLowMass_nonneg _ _)) (by positivity)

/-- Central term of (8), allowing any phase of modulus at most one and
any smoothed middle pulse with unit Fourier bound and the stated high-frequency envelope. -/
theorem signed_frozen_fourier_main (e₁ e₃ : Bool) (he : e₁=false ∨ e₃=false)
    {T C p a c : ℝ} (hT : 1 ≤ T) (hC : 0 ≤ C) (hp : 0 ≤ p) (hu : p ≤ 1/4)
    (ha : |a| ≤ 1) (hc : |c| ≤ 1) {phase G χ : ℝ → ℂ}
    (hphase : ∀ s, ‖phase s‖ ≤ 1) (hG : ∀ s, ‖G s‖ ≤ 1)
    (hχ : Continuous χ) (hχ₁ : ∀ s, ‖χ s‖ ≤ 1)
    (htail : ∀ s, signedFrequencyRadius T < |s| → ‖G (s/T)‖ ≤ C*(T/(signedMollifierRadius T*|s|))^160) :
    ‖∫ s, phase s*(signedPulseTransform e₁ p (a*(s/T))*signedPulseTransform e₃ p (c*(s/T)))*
      G (s/T)*χ s‖ ≤ (2*Real.pi*T^(-1/16:ℝ))*signedLowMass T χ+2*C*T⁻¹/159 := by
  have hT₀ : 0 < T := by linarith
  have ho (e : Bool) (x : ℝ) : ‖signedPulseTransform e p x‖ ≤ 1 := (signedPulseTransform_bound e hp x).trans (by linarith)
  apply low_and_high hT hC (by positivity) hχ
  · intro s _
    simp only [norm_mul]
    have hprod := signedOuterTransforms_cancel e₁ e₃ he hp hu ha hc (s/T)
    rw [norm_mul] at hprod
    have hm := (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hphase s)).trans
      (hprod.trans (mul_le_mul_of_nonneg_left (signed_cutoff_interpolation hT₀ s) (by positivity)))
    have hG' := (mul_le_of_le_one_right (by positivity) (hG (s/T))).trans hm
    exact (mul_le_mul_of_nonneg_right hG' (norm_nonneg _)).trans_eq (by ring)
  · intro s hs
    simp only [norm_mul]
    have hP := (mul_le_of_le_one_right (norm_nonneg _) (ho e₃ (c*(s/T)))).trans (ho e₁ (a*(s/T)))
    have hph := (mul_le_of_le_one_right (norm_nonneg _) hP).trans (hphase s)
    exact (mul_le_of_le_one_right (by positivity) (hχ₁ s)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hph).trans (htail s hs))

/-- Endpoint discrepancy terms use a Fourier supremum O(u), without cancellation. -/
theorem signed_frozen_fourier_error {T C A : ℝ} (hT : 1 ≤ T) (hC : 0 ≤ C) (hA : 0 ≤ A)
    {phase G χ : ℝ → ℂ} (hphase : ∀ s, ‖phase s‖ ≤ 1) (hχ : Continuous χ) (hχ₁ : ∀ s, ‖χ s‖ ≤ 1)
    (hG : ∀ s, ‖G s‖ ≤ A*signedMollifierRadius T)
    (htail : ∀ s, signedFrequencyRadius T < |s| → ‖G (s/T)‖ ≤ C*(T/(signedMollifierRadius T*|s|))^160) :
    ‖∫ s, phase s*G (s/T)*χ s‖ ≤ A*signedMollifierRadius T*signedLowMass T χ+2*C*T⁻¹/159 := by
  have hT₀ : 0 < T := by linarith
  have hu : 0 ≤ signedMollifierRadius T := Real.rpow_nonneg hT₀.le _
  apply low_and_high hT hC (mul_nonneg hA hu) hχ
  · intro s _
    simp only [norm_mul]
    have hw : 1 ≤ cubicWeight s := Real.one_le_rpow (by linarith [abs_nonneg s]) (by norm_num)
    have hh := (mul_le_of_le_one_left (norm_nonneg _) (hphase s)).trans (hG (s/T))
    exact (mul_le_mul_of_nonneg_right (hh.trans (le_mul_of_one_le_right (mul_nonneg hA hu) hw)) (norm_nonneg _)).trans_eq (by ring)
  · intro s hs
    simp only [norm_mul]
    exact (mul_le_of_le_one_right (by positivity) (hχ₁ s)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hphase s)).trans (htail s hs))

end Favard
#print axioms Favard.signed_frozen_fourier_main
#print axioms Favard.signed_frozen_fourier_error
