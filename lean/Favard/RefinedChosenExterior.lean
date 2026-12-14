import Favard.RefinedChosenEarlySquare
import Favard.RefinedChosenLateSquare

/-! The actual smoothed Fourier estimates and real spatial inverse input
give the finite-rate bound on a compact slope window. -/
noncomputable section
open MeasureTheory Set
namespace Favard

private theorem refinedEarly_budget_mono {μ : Measure ℝ} {d : ℕ → ℝ → ℝ} {i k m : ℕ}
    {B C : ℝ} (hBC : B ≤ C) (hd : ∀ᵐ t ∂μ, ∀ j, 0 < d j t)
    (hEarly : refinedLocalEarlyTest μ d i k m B) :
    refinedLocalEarlyTest μ d i k m C := by
  obtain ⟨R,hR,hI,hT,hB⟩ := hEarly
  have hPos : ∀ᵐ t ∂μ, 0 ≤ refinedWeight (smoothQ d i m t) (d m t) (R t) := by
    filter_upwards [hR,hd] with t hr ht
    unfold refinedWeight smoothQ
    exact mul_nonneg (mul_nonneg (div_nonneg (ht i).le (ht m).le)
      (Real.rpow_nonneg (ht m).le _)) (Real.rpow_nonneg hr.le _)
  refine ⟨R,hR,hI,⟨hT.1,hT.2.trans ?_⟩,⟨hB.1,hB.2.trans hBC⟩⟩
  exact mul_le_mul_of_nonneg_right hBC (integral_nonneg_of_ae hPos)

/-- The spatial inverse estimate suffices for the exterior rate on any
closed compact slope window inside the relevant band. -/
theorem refinedChosen_exterior_of_spatial {a b : ℝ} (ha : 1/2 < a)
    (hab : a < b) (hb : b < 1) (hsp : refinedSpatialInverseInput a b) :
    exteriorRateBound a b := by
  let a₀ := a/(1+a)
  let η := 3*a₀-1
  obtain ⟨ha₀,_,_⟩ := compact_slope_endpoints ha hab hb.le
  have hη : 0 < η := by dsimp [η,a₀]; linarith only [ha₀]
  obtain ⟨U,hU,hRate⟩ := refinedChosenRate_comparable hη
  let d := refinedSmoothRate refinedChosenTest
  have hd (n : ℕ) : ContinuousOn (d n) (Icc a b) :=
    (refinedSmoothRate_continuousOn refinedChosenTest n).mono (fun t ht => by
      change -1 < t
      linarith only [ht.1,ha])
  have hc (t : ℝ) (ht : t ∈ Icc a b) (j : ℕ) : energyIncrement j t ≤ U*d j t ∧
      d j t ≤ U*energyIncrement j t := by
    have h := (compact_slope_image_mem (show 0 ≤ a by linarith) ht).1
    have hu : 1+η ≤ normShift t := by
      rw [normShift,mul_div_assoc]
      dsimp [η,a₀]
      linarith only [h]
    exact hRate (ha.le.trans ht.1) (ht.2.trans hb.le) hu j
  have hp : ∀ᵐ t ∂volume.restrict (Ioc a b), ∀ j, 0 < d j t :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun t ht j =>
      pos_of_mul_pos_right
        ((energyIncrement_pos j (ha.trans_le ht.1.le) (ht.2.trans hb.le)).trans_le
          (hc t (Ioc_subset_Icc_self ht) j).1) (zero_le_one.trans hU))
  obtain ⟨B,hB,hEarly⟩ := refinedChosen_early_square ha hab hb hsp
  obtain ⟨C,hC,hLate⟩ := refinedChosen_late_square ha hab hb
  let S := max B C
  refine exterior_rate_of_refined_local_tests_weak_late (S := S) (d := d) ha hab hb.le hU
    (hB.trans (le_max_left B C)) hd hc hsp ?_ ?_
  · exact fun k hk i hi => refinedEarly_budget_mono (le_max_left B C) hp (hEarly k hk i hi)
  · intro k hk
    obtain ⟨hI,h⟩ := hLate k hk
    exact ⟨hI,h.trans (le_max_right B C)⟩

end Favard
#print axioms Favard.refinedChosen_exterior_of_spatial
