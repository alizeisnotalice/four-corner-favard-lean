import Favard.DualPower17Intervals
import Favard.RefinedGapRates

/-! Normalize the J2 spatial interval and apply the chosen-kernel exterior argument. -/
noncomputable section
open Set MeasureTheory

namespace Favard.Power17J2RateGlue
open DualPower17

theorem normalizedEndpoints :
    (45989/46171:ℝ) / (1+45989/46171) = 45989/92160 ∧
    (6899/6925:ℝ) / (1+6899/6925) = 6899/13824 := by
  norm_num

theorem spatialOfInterval
    (h : ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      IntervalMoment (45989/30720) (6899/4608) (1191/1000) ε) :
    refinedSpatialInverseInput (45989/46171) (6899/6925) := by
  apply refinedSpatialInverseInput_of_frozen (by norm_num) (by norm_num) (by norm_num)
  intro ε hε
  obtain ⟨C,hC,hCmom⟩ := h hε.1 hε.2
  refine ⟨C,hC,?_⟩
  intro z hz n
  rw [normalizedEndpoints.1,normalizedEndpoints.2] at hz
  exact hCmom z ⟨by linarith [hz.1],by linarith [hz.2]⟩ n

theorem exteriorRateOfInterval
    (h : ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      IntervalMoment (45989/30720) (6899/4608) (1191/1000) ε) :
    exteriorRateBound (45989/46171) (6899/6925) :=
  refined_gap_two_rate_of_spatial (spatialOfInterval h)

example (h : ∀ {ε : ℝ}, 0 < ε → ε < 1 →
    IntervalMoment (45989/30720) (6899/4608) (1191/1000) ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ W : ℝ → ℝ, IntegrableOn W (Ioc (45989/46171:ℝ) (6899/6925)) ∧
      ∀ᵐ t ∂volume.restrict (Ioc (45989/46171:ℝ) (6899/6925)),
        0 ≤ W t ∧ ∀ j k : ℕ, j ≤ k → energy j t / energyIncrement k t ≤ C*(1+j+W t) :=
  exteriorRateOfInterval h

#print axioms normalizedEndpoints
#print axioms spatialOfInterval
#print axioms exteriorRateOfInterval

end Favard.Power17J2RateGlue
