import Favard.ThirdRightCheapAdapter
import Favard.AdjacentDualPrefix
import Favard.DualRowsShard556
import Favard.DualRowsShard557

/-! A checked interval of the third ordinary cover. -/
noncomputable section
set_option maxHeartbeats 0
namespace Favard
open DualRows Set

theorem verifiedThirdOrdinary27To28 :
    exteriorRateBound (13811/13837) (7673/7687) := by
  apply exteriorRateBound_of_spatialInverseSquareBound
    (lo := (13811/27648)) (hi := (7673/15360))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro ε he he'
  let rows : Fin 2 → Template := ![row556Sharded, row557Sharded]
  have hc : ∀ i, Checked (rows i) := by
    intro i
    fin_cases i
    · exact row556Sharded_checked
    · exact row557Sharded_checked
  have h := normalizedCover rows hc (13811/9216) (7673/5120) (by
    intro u hu
    have hlow : (13811/9216) ≤ u := hu.1
    have hhigh : u ≤ (7673/5120) := hu.2
    have ha0 : (69055:ℝ)/46080 ≤ (13811/9216) := by norm_num
    have hlow0 : (69055:ℝ)/46080 ≤ u := ha0.trans hlow
    by_cases hnot0 : u ≤ (69056:ℝ)/46080
    · refine ⟨⟨0, by decide⟩, ?_, ?_⟩
      · change (69055:ℝ) ≤ (46080:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (46080:ℝ))).mp hlow0
      · change (46080:ℝ)*u ≤ (69056:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (46080:ℝ))).mp hnot0
    have ha1 : (69056:ℝ)/46080 ≤ (69056:ℝ)/46080 := by norm_num
    have hlow1 : (69056:ℝ)/46080 ≤ u := ha1.trans (lt_of_not_ge hnot0).le
    by_cases hnot1 : u ≤ (69057:ℝ)/46080
    · refine ⟨⟨1, by decide⟩, ?_, ?_⟩
      · change (69056:ℝ) ≤ (46080:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (46080:ℝ))).mp hlow1
      · change (46080:ℝ)*u ≤ (69057:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (46080:ℝ))).mp hnot1
    exact (hnot1 (hhigh.trans (by norm_num))).elim) he he'
  simpa only [show ((13811:ℝ)/9216)/3 = (13811:ℝ)/27648 by norm_num,
    show ((7673:ℝ)/5120)/3 = (7673:ℝ)/15360 by norm_num] using h

end Favard
