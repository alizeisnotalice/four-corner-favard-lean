import Favard.J3InverseToRefinedRate

/-! Glue uniform inverse moments across slope intervals. -/
noncomputable section
namespace Favard

/-- The larger of the two constants works on both closed normalized intervals. -/
theorem refinedSpatialInverseInput.append {a b c : ℝ}
    (left : refinedSpatialInverseInput a b) (right : refinedSpatialInverseInput b c) :
    refinedSpatialInverseInput a c := by
  intro ε hε
  obtain ⟨L, hL, hl⟩ := left ε hε
  obtain ⟨R, _, hr⟩ := right ε hε
  refine ⟨max L R, hL.trans (le_max_left _ _), ?_⟩
  intro z hz n
  have hn : 0 ≤ refinedRho ^ n := pow_nonneg (by norm_num [refinedRho]) _
  by_cases h : z ≤ b / (1+b)
  · obtain ⟨hint, hb⟩ := hl z ⟨hz.1, h⟩ n
    exact ⟨hint, hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)⟩
  · obtain ⟨hint, hb⟩ := hr z ⟨le_of_not_ge h, hz.2⟩ n
    exact ⟨hint, hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)⟩

/-- Restrict a row to its assigned slope interval, allowing overlaps with its neighbors. -/
theorem refinedSpatialInverseInput.of_row {a b grid lower upper rate : ℝ}
    (ha : 1/2 < a) (hab : a < b) (hb : b ≤ 1) (hg : 0 < grid)
    (hl : lower ≤ grid * (3 * (a/(1+a)))) (hu : grid * (3 * (b/(1+b))) ≤ upper)
    (hr : 0 ≤ rate) (hr' : rate ≤ refinedRho)
    (row : ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      J3InverseJoin.InverseMomentOn ε grid lower upper rate) :
    refinedSpatialInverseInput a b := by
  apply J3InverseJoin.refinedInput_of_coordinate ha hab hb hg rfl rfl hr hr'
  intro ε he he'
  exact J3InverseJoin.restrict hl hu (row he he')

end Favard
