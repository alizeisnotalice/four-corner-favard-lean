import Favard.RefinedMomentKernelBin
import Favard.FrozenPlancherel

/-! Plancherel for the concrete smoothed infinite angular increment. -/
noncomputable section
open MeasureTheory FourierTransform Complex
namespace Favard

private def chosenFourierAt (t : ℝ) (b : ℕ) (ξ : ℝ) : ℂ :=
  (refinedDiffMultiplier t ξ : ℂ)*(refinedChosenSpectrum (ξ/(4:ℝ)^b) : ℂ)

private theorem chosenFourierAt_continuous (t : ℝ) (b : ℕ) : Continuous (chosenFourierAt t b) := by
  unfold chosenFourierAt
  exact (Complex.continuous_ofReal.comp (refinedDiffMultiplier_continuous t)).mul
    (Complex.continuous_ofReal.comp (refinedChosenSpectrum.continuous.comp (continuous_id.div_const _)))

private theorem chosenFourierAt_integrable (t : ℝ) (b : ℕ) : Integrable (chosenFourierAt t b) := by
  have hkI : Integrable (fun ξ => refinedChosenSpectrum (ξ/(4:ℝ)^b)) := by
    simpa only [div_eq_inv_mul] using
      refinedChosenSpectrum.integrable.comp_mul_left' (inv_ne_zero (by positivity : (4:ℝ)^b ≠ 0))
  apply hkI.norm.mono' (chosenFourierAt_continuous t b).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ξ => by
    change ‖chosenFourierAt t b ξ‖ ≤ _
    rw [chosenFourierAt,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (refinedDiffMultiplier_nonneg t ξ)]
    exact mul_le_of_le_one_left (norm_nonneg _) (refinedDiffMultiplier_le_one t ξ)

private theorem chosenAngularProfile_inverse {t : ℝ} (ht : 0 ≤ t) (b : ℕ) :
    (fun x => (refinedAngularProfile refinedChosenTest b (t/(1+t)) x : ℂ)) = 𝓕⁻ (chosenFourierAt t b) := by
  funext x
  rw [refinedAngularProfile_eq_smooth _ _ ht,refinedKernel_fourierInv_eq]
  have he := refinedSmoothProfile_inverse refinedChosenTest
    (Complex.continuous_ofReal.measurable.comp refinedChosenSpectrum.continuous.measurable)
    (Complex.ofRealLI.toContinuousLinearMap.integrable_comp refinedChosenSpectrum.integrable)
    refinedChosenProfile_inverse b t x
  simpa only [chosenFourierAt,Function.comp_apply,mul_assoc] using he

private theorem inverse_fourier_integrable_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    𝓕⁻ (f-g) = 𝓕⁻ f-𝓕⁻ g := by
  funext x
  simp only [refinedKernel_fourierInv_eq,Pi.sub_apply,mul_sub]
  have h (u : ℝ → ℂ) (hu : Integrable u) : Integrable (fun ξ => refinedKernelPhase (ξ*x)*u ξ) := by
    have hm : Continuous (fun ξ : ℝ => refinedKernelPhase (ξ*x)) :=
      refinedKernelPhase_continuous.comp (continuous_id.mul continuous_const)
    refine hu.norm.mono' (hm.measurable.aemeasurable.mul hu.aemeasurable).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun ξ => by
      change ‖refinedKernelPhase (ξ*x)*u ξ‖ ≤ _
      rw [norm_mul,refinedKernelPhase_norm,one_mul]
  exact integral_sub (h _ hf) (h _ hg)

/-- Plancherel for the actual smoothed increment, in the coordinates used by
the angular reproducer. -/
theorem refinedChosenAngularIncrement_plancherel (b : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, (refinedAngularIncrement refinedChosenTest b (t/(1+t)) x)^2) =
      ∫ ξ, (refinedDiffMultiplier t ξ)^2*(refinedKernelDifference refinedChosenSpectrum b ξ)^2 := by
  let z := t/(1+t)
  let H := refinedAngularIncrement refinedChosenTest b z
  let G := fun x => (H x : ℂ)
  let P := chosenFourierAt t (b+1)-chosenFourierAt t b
  have hH : Integrable H :=
    ((refinedAngularProfile_L1 refinedChosenTest refinedChosenProfile.integrable (b+1) z).1).sub
      ((refinedAngularProfile_L1 refinedChosenTest refinedChosenProfile.integrable b z).1)
  have hGI : Integrable G := Complex.ofRealLI.toContinuousLinearMap.integrable_comp hH
  have hP : Integrable P := (chosenFourierAt_integrable t (b+1)).sub (chosenFourierAt_integrable t b)
  have hPC : Continuous P := (chosenFourierAt_continuous t (b+1)).sub (chosenFourierAt_continuous t b)
  have he : 𝓕⁻ P = G := by
    dsimp only [P]
    rw [inverse_fourier_integrable_sub (chosenFourierAt_integrable _ _) (chosenFourierAt_integrable _ _),
      ← chosenAngularProfile_inverse ht,← chosenAngularProfile_inverse ht]
    funext x
    change _ - _ = (↑(refinedAngularProfile refinedChosenTest (b+1) z x-
      refinedAngularProfile refinedChosenTest b z x):ℂ)
    rw [Complex.ofReal_sub]
  have hpF : Integrable (𝓕 P) := by
    have hn : Integrable (fun x => G (-x)) := by
      simpa only [neg_one_mul] using hGI.comp_mul_left' (R := -1) (by norm_num)
    apply hn.congr
    exact Filter.Eventually.of_forall fun ξ => by
      change G (-ξ) = 𝓕 P ξ
      rw [← he,Real.fourierInv_eq_fourier_neg,neg_neg]
  have hF : 𝓕 G = P := by rw [← he]; exact hPC.fourier_fourierInv_eq hP hpF
  have hG₂ : MemLp G 2 := by
    apply (integrable_norm_rpow_iff hGI.aestronglyMeasurable (by norm_num) (by simp)).mp
    have hI := (refinedAngularIncrement_L2 refinedChosenTest refinedChosenProfile.integrable b z).1
    simpa only [G, ENNReal.toReal_ofNat,Real.rpow_ofNat,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hI
  have hParseval := (classicalFourier_energy hGI hG₂).symm
  rw [hF] at hParseval
  change (∫ x, H x^2) = _
  calc
    _ = ∫ x, ‖G x‖^2 := by simp [G,Complex.norm_real,Real.norm_eq_abs]
    _ = ∫ ξ, ‖P ξ‖^2 := hParseval
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ => by
        change ‖P ξ‖^2 = (refinedDiffMultiplier t ξ)^2*(refinedKernelDifference refinedChosenSpectrum b ξ)^2
        have hp : P ξ = ((refinedDiffMultiplier t ξ * refinedKernelDifference refinedChosenSpectrum b ξ : ℝ) : ℂ) := by
          simp only [P,chosenFourierAt,Pi.sub_apply,refinedKernelDifference,Complex.ofReal_mul,Complex.ofReal_sub,mul_sub]
        rw [hp,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow]

end Favard
