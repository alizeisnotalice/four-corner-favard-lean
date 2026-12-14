import Favard.ThirdRightCheapAdapter
import Favard.AdjacentDualPrefix
import Favard.DualRowsShard2008
import Favard.DualRowsShard514
import Favard.DualRowsShard2013
import Favard.DualRowsShard2038

/-! A checked interval of the third ordinary cover. -/
noncomputable section
set_option maxHeartbeats 0
namespace Favard
open DualRows Set

theorem verifiedThirdOrdinary36To39 :
    exteriorRateBound (30697/30743) (1535/1537) := by
  apply exteriorRateBound_of_spatialInverseSquareBound
    (lo := (30697/61440)) (hi := (1535/3072))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro ε he he'
  let rows : Fin 4 → Template := ![row2008Sharded, row514Sharded, row2013Sharded, row2038Sharded]
  have hc : ∀ i, Checked (rows i) := by
    intro i
    fin_cases i
    · exact row2008Sharded_checked
    · exact row514Sharded_checked
    · exact row2013Sharded_checked
    · exact row2038Sharded_checked
  have h := normalizedCover rows hc (30697/20480) (1535/1024) (by
    intro u hu
    have hlow : (30697/20480) ≤ u := hu.1
    have hhigh : u ≤ (1535/1024) := hu.2
    have ha0 : (30697:ℝ)/20480 ≤ (30697/20480) := by norm_num
    have hlow0 : (30697:ℝ)/20480 ≤ u := ha0.trans hlow
    by_cases hnot0 : u ≤ (30698:ℝ)/20480
    · refine ⟨⟨0, by decide⟩, ?_, ?_⟩
      · change (30697:ℝ) ≤ (20480:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (20480:ℝ))).mp hlow0
      · change (20480:ℝ)*u ≤ (30698:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (20480:ℝ))).mp hnot0
    have ha1 : (34535:ℝ)/23040 ≤ (30698:ℝ)/20480 := by norm_num
    have hlow1 : (34535:ℝ)/23040 ≤ u := ha1.trans (lt_of_not_ge hnot0).le
    by_cases hnot1 : u ≤ (34536:ℝ)/23040
    · refine ⟨⟨1, by decide⟩, ?_, ?_⟩
      · change (34535:ℝ) ≤ (23040:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (23040:ℝ))).mp hlow1
      · change (23040:ℝ)*u ≤ (34536:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (23040:ℝ))).mp hnot1
    have ha2 : (46048:ℝ)/30720 ≤ (34536:ℝ)/23040 := by norm_num
    have hlow2 : (46048:ℝ)/30720 ≤ u := ha2.trans (lt_of_not_ge hnot1).le
    by_cases hnot2 : u ≤ (46049:ℝ)/30720
    · refine ⟨⟨2, by decide⟩, ?_, ?_⟩
      · change (46048:ℝ) ≤ (30720:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (30720:ℝ))).mp hlow2
      · change (30720:ℝ)*u ≤ (46049:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (30720:ℝ))).mp hnot2
    have ha3 : (82888:ℝ)/55296 ≤ (46049:ℝ)/30720 := by norm_num
    have hlow3 : (82888:ℝ)/55296 ≤ u := ha3.trans (lt_of_not_ge hnot2).le
    by_cases hnot3 : u ≤ (82890:ℝ)/55296
    · refine ⟨⟨3, by decide⟩, ?_, ?_⟩
      · change (82888:ℝ) ≤ (55296:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (55296:ℝ))).mp hlow3
      · change (55296:ℝ)*u ≤ (82890:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (55296:ℝ))).mp hnot3
    exact (hnot3 (hhigh.trans (by norm_num))).elim) he he'
  simpa only [show ((30697:ℝ)/20480)/3 = (30697:ℝ)/61440 by norm_num,
    show ((1535:ℝ)/1024)/3 = (1535:ℝ)/3072 by norm_num] using h

end Favard
