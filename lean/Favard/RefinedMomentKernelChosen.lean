import Favard.RefinedMomentKernelProfile
import Favard.RefinedMomentKernelScaled
import Favard.RefinedMomentSmoothUpper

/-! The concrete smoothing profile instantiated in the spatial and Fourier estimates. -/
noncomputable section
open MeasureTheory FourierTransform SchwartzMap
open scoped BoundedContinuousFunction SchwartzMap
namespace Favard

/-- Bounded continuous representative of the concrete smoothing profile. -/
abbrev refinedChosenTest : ℝ →ᵇ ℝ := refinedChosenProfile.toBoundedContinuousFunction

/-- Uniform two-sided comparison for the concrete smoothed rate on compact
slope windows separated from the tiling endpoint. -/
theorem refinedChosenRate_comparable {η : ℝ} (hη : 0 < η) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ {t : ℝ}, 1/2 ≤ t → t ≤ 1 → 1+η ≤ normShift t → ∀ j,
      energyIncrement j t ≤ U*refinedSmoothRate refinedChosenTest j t ∧
      refinedSmoothRate refinedChosenTest j t ≤ U*energyIncrement j t := by
  let C := max ‖refinedChosenTest‖ (SchwartzMap.seminorm ℝ 3 0 refinedChosenProfile)
  apply refinedSmoothRate_comparable refinedChosenTest hη (by norm_num : (0:ℝ) < 1/1024)
    (show 0 ≤ C by exact (norm_nonneg _).trans (le_max_left _ _))
    refinedChosenProfile_nonneg (fun _ hx => refinedChosenProfile_lower hx)
  · exact fun x => (refinedChosenTest.norm_coe_le_norm x).trans (le_max_left _ _)
  · intro x hx
    exact (refinedChosenProfile_tail 3 (abs_pos.mp (zero_lt_one.trans_le hx))).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

/-- The actual Fourier square estimate with arbitrarily high polynomial error
order, for the explicit compactly supported spectrum. -/
theorem refinedChosenProfile_square_bound (b m : ℕ) {t δ : ℝ}
    (ht : 0 ≤ t) (hδ : 0 < δ) (h₁ : 1+δ ≤ normShift t) (h₂ : 1+δ ≤ 3-normShift t) :
    let M := ‖refinedChosenSpectrum.toBoundedContinuousFunction‖
    let C := SchwartzMap.seminorm ℝ m 0 refinedChosenProfile
    (∫ ξ, refinedDiffMultiplier t ξ * (refinedKernelDifference refinedChosenSpectrum b ξ)^2) ≤
      M*(2*refinedSmoothRate refinedChosenTest b t+
        (5/2)*((4:ℝ)^b*(C*((4:ℝ)^b*δ)^(-(m:ℝ))))) := by
  apply refinedSmoothProfile_spectral_square_tail refinedChosenTest
    refinedChosenSpectrum.continuous.measurable refinedChosenSpectrum.integrable
    refinedChosenProfile_inverse (norm_nonneg _) refinedChosenSpectrum_nonneg
    (fun ξ => (le_abs_self _).trans (refinedChosenSpectrum.toBoundedContinuousFunction.norm_coe_le_norm ξ))
    (fun h => refinedChosenSpectrum_radial h)
    b ht hδ (apply_nonneg _ _) (Nat.cast_nonneg m) refinedChosenProfile_even ?_ h₁ h₂
  intro y hy
  have hy₀ : 0 < |y| := hδ.trans_le hy
  change |refinedChosenProfile y| ≤ _
  simpa only [Real.rpow_neg hy₀.le,Real.rpow_natCast,div_eq_mul_inv] using
    refinedChosenProfile_tail m (abs_pos.mp hy₀)

/-- Actual reproduction of the smoothed increment for the concrete spectrum,
by one real Schwartz kernel dilated to scale `4^b`. -/
theorem refinedChosenAngularIncrement_reproduced (b : ℕ) (z x : ℝ) :
    (∫ w, refinedScaledReproducer (1/8) (by norm_num) b (z-w) *
        refinedAngularIncrement refinedChosenTest b w x) =
      refinedAngularIncrement refinedChosenTest b z x := by
  exact refinedAngularIncrement_reproduced refinedChosenTest
    (Complex.continuous_ofReal.measurable.comp refinedChosenSpectrum.continuous.measurable)
    (Complex.ofRealLI.toContinuousLinearMap.integrable_comp refinedChosenSpectrum.integrable)
    refinedChosenProfile_inverse (by norm_num)
    (fun ξ h => by
      change (refinedChosenSpectrum ξ : ℂ) = 0
      rw [refinedChosenSpectrum_off h,Complex.ofReal_zero]) b z x

end Favard
