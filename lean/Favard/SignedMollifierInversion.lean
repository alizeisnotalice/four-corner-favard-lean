import Favard.DigitFourier
import Mathlib.Analysis.Fourier.Inversion

/-! Fourier inversion against an arbitrary finite law at the scaling of signed-triples (8). -/
noncomputable section
open MeasureTheory Finset
open scoped FourierTransform
namespace Favard

theorem signedFourierIntegral (F : ℝ → ℂ) (s : ℝ) :
    𝓕 F s = ∫ x, fourierAtom x s * F x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1
  funext x
  rw [smul_eq_mul]
  congr 2
  unfold phaseRate
  push_cast
  ring

/-- Inversion for the expectation of a translated test with finitely supported
real weights. The characteristic function has the negative-exponent convention. -/
theorem signedFiniteLaw_fourier_inversion {ι : Type*} [Fintype ι] (w Y : ι → ℝ)
    {F : ℝ → ℂ} (hF : Continuous F) (hI : Integrable F) (hFI : Integrable (𝓕 F))
    {T : ℝ} (hT : 0 < T) (v : ℝ) :
    (T : ℂ) * (∑ i, (w i : ℂ) * F (v-T*Y i)) =
      ∫ ξ : ℝ, fourierAtom (-v/T) ξ * 𝓕 F (ξ/T) *
        (∑ i, (w i : ℂ) * fourierAtom (Y i) ξ) := by
  let G (i : ι) (r : ℝ) := fourierAtom r (-(v-T*Y i)) * 𝓕 F r
  have hG (i : ι) : Integrable (G i) := by
    have hcont : Continuous (fun r => fourierAtom r (-(v-T*Y i))) := by
      unfold fourierAtom phaseRate
      fun_prop
    exact hFI.mono (hcont.aestronglyMeasurable.mul hFI.aestronglyMeasurable)
      (ae_of_all _ fun r => by simp [G,norm_mul,norm_fourierAtom])
  have hInv (i : ι) : (∫ r, G i r) = F (v-T*Y i) := by
    rw [← hI.fourierInv_fourier_eq hFI (hF.continuousAt (x:=v-T*Y i)),
      Real.fourierInv_eq_fourier_neg, signedFourierIntegral]
  have hphase (i : ι) (ξ : ℝ) : fourierAtom (ξ/T) (-(v-T*Y i)) =
      fourierAtom (-v/T) ξ * fourierAtom (Y i) ξ := by
    unfold fourierAtom phaseRate
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hT.ne']
    ring
  have hterm (i : ι) : Integrable (fun ξ : ℝ => (w i : ℂ) * G i (ξ/T)) := by
    simpa only [div_eq_mul_inv, mul_comm _ T⁻¹] using
      ((hG i).comp_mul_left' (R := T⁻¹) (inv_ne_zero hT.ne')).const_mul (w i : ℂ)
  have he (ξ : ℝ) : fourierAtom (-v/T) ξ * 𝓕 F (ξ/T) *
      (∑ i, (w i : ℂ) * fourierAtom (Y i) ξ) = ∑ i, (w i : ℂ)*G i (ξ/T) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by dsimp only [G]; rw [hphase]; ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hterm i), mul_sum]
  apply sum_congr rfl
  intro i _
  rw [integral_const_mul, Measure.integral_comp_div, abs_of_pos hT, Complex.real_smul, hInv]
  ring

end Favard
