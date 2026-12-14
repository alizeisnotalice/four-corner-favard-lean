import Favard.RefinedMomentKernelPlancherel
import Favard.RefinedMomentKernelMultiplier

/-! The pointwise spectral interpolation for the actual smoothed increment. -/
noncomputable section
open MeasureTheory
open scoped SchwartzMap
namespace Favard

/-- Integrability of every nonnegative power moment with the chosen squared cutoff difference. -/
theorem refinedChosenSpectrum_moment_integrable (b : ℕ) (t s : ℝ) (hs : 0 ≤ s) :
    Integrable (fun ξ => refinedDiffMultiplier t ξ^s *
      (refinedKernelDifference refinedChosenSpectrum b ξ)^2) := by
  let D := refinedKernelDifference refinedChosenSpectrum b
  let M := ‖refinedChosenSpectrum.toBoundedContinuousFunction‖
  have hD₀ (ξ : ℝ) : 0 ≤ D ξ := (refinedChosenDifference_quadratic b ξ).1
  have hD₁ (ξ : ℝ) : D ξ ≤ M := by
    change refinedChosenSpectrum (ξ/(4:ℝ)^(b+1))-refinedChosenSpectrum (ξ/(4:ℝ)^b) ≤ _
    exact (sub_le_self _ (refinedChosenSpectrum_nonneg _)).trans
      ((le_abs_self _).trans (refinedChosenSpectrum.toBoundedContinuousFunction.norm_coe_le_norm _))
  have hDC : Continuous D := by
    unfold D refinedKernelDifference
    exact (refinedChosenSpectrum.continuous.comp (continuous_id.div_const _)).sub
      (refinedChosenSpectrum.continuous.comp (continuous_id.div_const _))
  have hscale (i : ℕ) : Integrable (fun ξ => refinedChosenSpectrum (ξ/(4:ℝ)^i)) := by
    simpa only [div_eq_inv_mul] using refinedChosenSpectrum.integrable.comp_mul_left'
      (inv_ne_zero (by positivity : (4:ℝ)^i ≠ 0))
  have hDI : Integrable D := (hscale (b+1)).sub (hscale b)
  have hM := (hDI.norm.const_mul M)
  have hMeas : Measurable (fun ξ => refinedDiffMultiplier t ξ^s*D ξ^2) :=
    (((Real.continuous_rpow_const hs).comp (refinedDiffMultiplier_continuous t)).mul (hDC.pow _)).measurable
  refine hM.mono' hMeas.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun ξ => by
    have ha₀ : 0 ≤ refinedDiffMultiplier t ξ^s := Real.rpow_nonneg (refinedDiffMultiplier_nonneg t ξ) _
    have ha₁ : refinedDiffMultiplier t ξ^s ≤ 1 :=
      Real.rpow_le_one (refinedDiffMultiplier_nonneg t ξ) (refinedDiffMultiplier_le_one t ξ) hs
    change ‖refinedDiffMultiplier t ξ^s * D ξ^2‖ ≤ M*‖D ξ‖
    rw [Real.norm_of_nonneg (mul_nonneg ha₀ (sq_nonneg _)),Real.norm_of_nonneg (hD₀ ξ)]
    exact (mul_le_of_le_one_left (sq_nonneg _) ha₁).trans
      (by rw [pow_two]; exact mul_le_mul_of_nonneg_right (hD₁ ξ) (hD₀ ξ))

/-- The pointwise spatial Plancherel energy interpolates between the exact
linear spectral term and the (5/2) angular spectral moment. -/
theorem refinedChosenAngularIncrement_interpolate (b : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, (refinedAngularIncrement refinedChosenTest b (t/(1+t)) x)^2) ≤
      (∫ ξ, refinedDiffMultiplier t ξ*(refinedKernelDifference refinedChosenSpectrum b ξ)^2)^(1/3:ℝ) *
      (∫ ξ, refinedDiffMultiplier t ξ^(5/2:ℝ)*(refinedKernelDifference refinedChosenSpectrum b ξ)^2)^(2/3:ℝ) := by
  rw [refinedChosenAngularIncrement_plancherel b ht]
  exact refined_fourier_interpolation (refinedDiffMultiplier_nonneg t) (fun _ => sq_nonneg _)
    (by simpa only [Real.rpow_one] using refinedChosenSpectrum_moment_integrable b t 1 (by norm_num))
    (refinedChosenSpectrum_moment_integrable b t (5/2) (by norm_num))

end Favard
