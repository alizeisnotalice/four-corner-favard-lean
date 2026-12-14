import Favard.J3InverseJoinGeneric
import Favard.RefinedChosenExterior

/-! Use a checked spatial moment in its exact slope interval. -/
noncomputable section
open Set
namespace Favard.J3InverseJoin

theorem refinedInput_of_coordinate {a b grid lower upper rate : ℝ}
    (ha : 1/2 < a) (hab : a < b) (hb : b ≤ 1) (hg : 0 < grid)
    (hl : grid * (3 * (a/(1+a))) = lower)
    (hu : grid * (3 * (b/(1+b))) = upper)
    (hr : 0 ≤ rate) (hr' : rate ≤ refinedRho)
    (h : ∀ {ε : ℝ}, 0 < ε → ε < 1 → InverseMomentOn ε grid lower upper rate) :
    refinedSpatialInverseInput a b := by
  apply refinedSpatialInverseInput_of_frozen ha hab hb
  intro ε hε
  obtain ⟨K,hK,hbound⟩ := h hε.1 hε.2
  refine ⟨K,hK,?_⟩
  intro z hz n
  have hz' : grid * (3*z) ∈ Icc lower upper := by
    rw [← hl, ← hu]
    exact ⟨mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz.1 (by norm_num)) hg.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz.2 (by norm_num)) hg.le⟩
  obtain ⟨hint,hbnd⟩ := hbound z hz' n
  exact ⟨hint,hbnd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hr' n) hK)⟩

end Favard.J3InverseJoin
