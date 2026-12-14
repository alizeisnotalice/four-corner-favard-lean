import Favard.ThirdRightCheapAdapter
import Favard.AdjacentDualPrefix
import Favard.DualRowsShard554
import Favard.DualRowsShard555

/-! A checked interval of the third ordinary cover. -/
noncomputable section
set_option maxHeartbeats 0
namespace Favard
open DualRows Set

theorem verifiedThirdOrdinaryLeft :
    exteriorRateBound (69053/69187) (13811/13837) := by
  apply exteriorRateBound_of_spatialInverseSquareBound
    (lo := (69053/138240)) (hi := (13811/27648))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro ε he he'
  let rows : Fin 2 → Template := ![row554Sharded, row555Sharded]
  have hc : ∀ i, Checked (rows i) := by
    intro i
    fin_cases i
    · exact row554Sharded_checked
    · exact row555Sharded_checked
  have h := normalizedCover rows hc (69053/46080) (13811/9216) (by
    intro u hu
    have hlow : (69053/46080) ≤ u := hu.1
    have hhigh : u ≤ (13811/9216) := hu.2
    have ha0 : (69053:ℝ)/46080 ≤ (69053/46080) := by norm_num
    have hlow0 : (69053:ℝ)/46080 ≤ u := ha0.trans hlow
    by_cases hnot0 : u ≤ (69054:ℝ)/46080
    · refine ⟨⟨0, by decide⟩, ?_, ?_⟩
      · change (69053:ℝ) ≤ (46080:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (46080:ℝ))).mp hlow0
      · change (46080:ℝ)*u ≤ (69054:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (46080:ℝ))).mp hnot0
    have ha1 : (69054:ℝ)/46080 ≤ (69054:ℝ)/46080 := by norm_num
    have hlow1 : (69054:ℝ)/46080 ≤ u := ha1.trans (lt_of_not_ge hnot0).le
    by_cases hnot1 : u ≤ (69055:ℝ)/46080
    · refine ⟨⟨1, by decide⟩, ?_, ?_⟩
      · change (69054:ℝ) ≤ (46080:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (46080:ℝ))).mp hlow1
      · change (46080:ℝ)*u ≤ (69055:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (46080:ℝ))).mp hnot1
    exact (hnot1 (hhigh.trans (by norm_num))).elim) he he'
  simpa only [show ((69053:ℝ)/46080)/3 = (69053:ℝ)/138240 by norm_num,
    show ((13811:ℝ)/9216)/3 = (13811:ℝ)/27648 by norm_num] using h

end Favard
