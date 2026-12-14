import Favard.ExteriorRows
import Favard.ExteriorSummabilityConclude
import Favard.ExteriorVanish
import Favard.LaplaceRecoveryMoment
import Favard.RelativeGrowth
import Favard.RelativeSpatialSlope
import Favard.InverseSlopeSpatial

/-! Exterior order from the two largest certificate families; reductions for the exact coefficient. -/
noncomputable section
open MeasureTheory Set
namespace Favard

theorem exterior_difference_moment {a b : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ exteriorDifferenceMomentInput a b C := by
  rcases hab.eq_or_lt with rfl | hh
  · exact ⟨1,zero_lt_one,fun m l _ => by simp [exteriorTau]; positivity⟩
  obtain ⟨C,hC,h⟩ := exists_relative_square_increment_bound ha hh hb
  refine ⟨C,hC,fun m l hl => ?_⟩
  simpa only [sq_abs, integral_Icc_eq_integral_Ioc, exteriorTau] using h m l hl

theorem exterior_rate_of_growth {a b c : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hc : 0 < c) (h : ∀ m l : ℕ, ∀ t ∈ Icc a b,
      c*(7/8:ℝ)^l*energyIncrement m t ≤ energyIncrement (m+l) t) : exteriorRateBound a b := by
  obtain ⟨C,hC,hs⟩ := exterior_difference_moment ha hab hb
  apply exteriorRateBound_of_summable ha hab hb
  apply summable_recipCost_of_growth_relativeSquare ha hab hb hc hC.le h
  intro m l hl
  rw [intervalIntegral.integral_of_le hab]; exact hs m l hl

theorem exterior_rate_of_spatial_inverse {a b : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (h : ∀ r ∈ Ioo (0:ℝ) 1, ∃ H ≥ 0, ∀ z ∈ Icc (a/(1+a)) (b/(1+b)), ∀ n : ℕ,
      (∫ x in Icc (-1+r) (1-r), (relativeProfile n z x)⁻¹^2) ≤ H*(2309/2000:ℝ)^n) :
    exteriorRateBound a b := by
  obtain ⟨C,hC,hs⟩ := exteriorInverseMomentInput_of_spatial ha hab hb h
  obtain ⟨H,hH,hx⟩ := exterior_difference_moment ha hab hb
  exact exteriorRateBound_of_summable ha hab hb
    (summable_recipCost_of_relative_moments ha hab hb hC hH.le hs hx)

theorem results_of_row_rates_cubic_laplace
    (hr : ∀ c : ℝ, 1/2 < c → c < 1 → ∀ b : Cover.Band, ∀ r ∈ b.rows,
      patchRateBound (rowSlopeSet c b r))
    (hc : ∀ c : ℝ, 1/2 < c → c < 1 → exteriorCubicExhaustion c 1)
    (hl : shellLaplaceLaw) : OrderStatement ∧ LimitStatement := by
  have h := fun c ha hb => exteriorRateBound_of_rows ha (hr c ha hb)
  exact results_of_exterior_and_recovery (exteriorVanishing_of_rate_cubic h hc)
    (normalizedShellRecovery_of_shellLaplaceLaw hl)
end Favard
