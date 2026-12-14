import Favard.BalancedHistoryEndpoint
import Favard.BalancedHistoryMoment

/-! The coordinate-aligned union of the two balanced zones. -/
noncomputable section
open Set MeasureTheory
namespace Favard.BalancedSchedule

/-- Global endpoint moment, with explicit spatial and lower-run inputs in the
two original zones. The zones meet at `u = 3/2 - 1/8192`. -/
theorem balanced_endpoint_moment {C₁ C₂ W₁ W₂ : ℝ} {d₁ d₂ : ℕ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (sp₁ : ∀ r ∈ Ioo (0:ℝ) 1, ∃ H ≥ 0, ∀ s ∈ Icc ((12287:ℝ)/24576) (1/2), ∀ n : ℕ,
      (∫ x in Icc (-1+r) (1-r), (relativeProfile n s x)⁻¹^5) ≤ H*(366947/100000:ℝ)^n)
    (sp₂ : ∀ r ∈ Ioo (0:ℝ) 1, ∃ H ≥ 0, ∀ s ∈ Icc ((138221:ℝ)/276480) (12287/24576), ∀ n : ℕ,
      (∫ x in Icc (-1+r) (1-r), (relativeProfile n s x)⁻¹^5) ≤ H*(265930/100000:ℝ)^n)
    (runs₁ : layerRunInput (12287/12289) 1 (366947/100000) zone1Layers d₁ C₁ W₁)
    (runs₂ : layerRunInput (138221/138259) (12287/12289) (265930/100000) zone2Layers d₂ C₂ W₂) :
    delayedHistoryMomentInput (138221/138259) 1 := by
  have hcoord : ((12287:ℝ)/12289)/(1+12287/12289) = 12287/24576 := by norm_num
  have hcoord' : ((138221:ℝ)/138259)/(1+138221/138259) = 138221/276480 := by norm_num
  have hcoord₁ : (1:ℝ)/(1+1) = 1/2 := by norm_num
  apply historyMoment_append (b:=12287/12289) (by norm_num) (by norm_num) (by norm_num) le_rfl
  · exact historyMoment_of_spatial_and_runs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hC₂ zone2_partition zone2_finalCost zone_two_log_bound
      (by rw [hcoord',hcoord]; exact sp₂) runs₂
  · exact historyMoment_of_spatial_and_runs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hC₁ zone1_partition zone1_finalCost zone_one_log_bound
      (by rw [hcoord,hcoord₁]; exact sp₁) runs₁

end Favard.BalancedSchedule
