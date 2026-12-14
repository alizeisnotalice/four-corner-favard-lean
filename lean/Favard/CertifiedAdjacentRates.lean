import Favard.CertifiedAdjacentPrefix

/-! Compact exterior majorants on every interval ending at the current certified cutoff. -/
noncomputable section
open Set
namespace Favard

theorem exteriorRateBound_append {a b c : ℝ} (h₁ : exteriorRateBound a b)
    (h₂ : exteriorRateBound b c) : exteriorRateBound a c := by
  let R := fun i : Bool => if i then Ioc b c else Ioc a b
  apply patchRateBound_of_finite_cover measurableSet_Ioc R
  · intro i
    cases i with
    | false => exact measurableSet_Ioc (a:=a) (b:=b)
    | true => exact measurableSet_Ioc (a:=b) (b:=c)
  · intro t ht
    have ht' : t ∈ Ioc a c := ht
    by_cases hh : t ≤ b
    · exact ⟨false, show t ∈ Ioc a b from ⟨ht'.1,hh⟩⟩
    · exact ⟨true, show t ∈ Ioc b c from ⟨lt_of_not_ge hh,ht'.2⟩⟩
  · intro i
    cases i with
    | false => exact h₁
    | true => exact h₂

theorem rate_certifiedPrefix {c : ℝ} (hc : 1/2 < c) : exteriorRateBound c (821/1099) := by
  have h : bandContinuousRowGrowth .first := cover_first_continuous_growth
  have h1 := rate_initialRegion_of_first_continuous h hc
  have h2 := exteriorRateBound_append h1 certified_rate_second_dual_interval
  have h3 := exteriorRateBound_append h2 (rate_secondRegion_tail h)
  have h4 := exteriorRateBound_append h3 certified_rate_third_dual_interval
  have h5 := exteriorRateBound_append h4 rate_thirdRegion_tail
  have h6 := exteriorRateBound_append h5 certified_rate_fourth_dual_interval
  have h7 := exteriorRateBound_append h6 rate_between_dual_intervals
  have h8 := exteriorRateBound_append h7 certified_rate_fifth_dual_interval
  have h9 : exteriorRateBound (41/55) (1231/1649) :=
    exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) DualRows.inverseSquareFirstBandNextGap
  have h10 : exteriorRateBound (1231/1649) (821/1099) :=
    exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) spatialInverseSquareBound_rows324_326
  exact exteriorRateBound_append (exteriorRateBound_append h8 h9) h10

end Favard
