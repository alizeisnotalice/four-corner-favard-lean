import Favard.CompactRoutes
import Favard.DualRowsFirstGap

/-! A concrete unconditional closed exterior interval, containing the exceptional slope 2/3. -/
noncomputable section
open Set MeasureTheory
namespace Favard

/-- Zero-based archive entry 208 is numbered 209 in the public row list. -/
theorem certified_rate_at_two_thirds : exteriorRateBound (1727/2593) (2/3) := by
  apply exterior_rate_of_spatial_inverse (by norm_num) (by norm_num) (by norm_num)
  intro ε hε
  obtain ⟨H,hH,hm⟩ := DualRows.inverseSquare208 hε.1 hε.2
  refine ⟨H,hH,?_⟩
  intro z hz n
  have hz' : z ∈ Icc (1727/4320:ℝ) (2/5) := by norm_num at hz ⊢; exact hz
  have hz₁ : z < 1 := by linarith [hz'.2]
  have hfun : (fun x => relativeProfile n z x) = frozenTail n z :=
    DualSpatial.transferProfile_eq_frozenTail n hz₁
  simpa only [hfun] using (hm z hz' n).2

theorem certified_interval_order_at_two_thirds :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 2 ≤ n →
      (n:ℝ)*(∫ t in (1727/2593:ℝ)..(2/3), slopeLength n t) ≤ B*Real.log n :=
  exteriorIntervalOrder_of_rate (by norm_num) (by norm_num) (by norm_num) certified_rate_at_two_thirds

theorem certified_rate_around_two_thirds : exteriorRateBound (1727/2593) (1729/2591) := by
  apply exterior_rate_of_spatial_inverse (by norm_num) (by norm_num) (by norm_num)
  intro ε hε
  obtain ⟨H,hH,hm⟩ := DualRows.inverseSquareFirstGap hε.1 hε.2
  refine ⟨H,hH,?_⟩
  intro z hz n
  have hz' : z ∈ Icc (1727/4320:ℝ) (1729/4320) := by norm_num at hz ⊢; exact hz
  have hz₁ : z < 1 := by linarith [hz'.2]
  have hfun : (fun x => relativeProfile n z x) = frozenTail n z :=
    DualSpatial.transferProfile_eq_frozenTail n hz₁
  simpa only [hfun] using (hm z hz' n).2

theorem certified_interval_order_around_two_thirds :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 2 ≤ n →
      (n:ℝ)*(∫ t in (1727/2593:ℝ)..(1729/2591), slopeLength n t) ≤ B*Real.log n :=
  exteriorIntervalOrder_of_rate (by norm_num) (by norm_num) (by norm_num) certified_rate_around_two_thirds

end Favard
