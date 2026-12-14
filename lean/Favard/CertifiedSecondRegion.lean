import Favard.SecondRegion
import Favard.SplineFirstRegion
import Favard.DualRowsSecondGap

/-! Two-sided projection length order up to slope 457/623. -/
noncomputable section
open MeasureTheory Set
namespace Favard

theorem certified_rate_second_dual_interval : exteriorRateBound (101/139) (91/125) := by
  apply exterior_rate_of_spatial_inverse (by norm_num) (by norm_num) (by norm_num)
  intro ε hε
  obtain ⟨H,hH,hm⟩ := DualRows.inverseSquareSecondGap hε.1 hε.2
  refine ⟨H,hH,?_⟩
  intro z hz n
  have hz' : z ∈ Icc (1818/4320 : ℝ) (1820/4320) := by
    norm_num at hz ⊢
    exact hz
  have hz₁ : z < 1 := by linarith [hz'.2]
  have hfun : (fun x => relativeProfile n z x) = frozenTail n z :=
    DualSpatial.transferProfile_eq_frozenTail n hz₁
  simpa only [hfun] using (hm z hz' n).2

theorem secondRegion_two_sided :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      c * Real.log n ≤ (n : ℝ) * (∫ t in (1/2 : ℝ)..(457/623), slopeLength n t) ∧
      (n : ℝ) * (∫ t in (1/2 : ℝ)..(457/623), slopeLength n t) ≤ C * Real.log n :=
  secondRegion_two_sided_of_first_continuous cover_first_continuous_growth certified_rate_second_dual_interval

end Favard
