import Favard.ThirdRightCheapAdapter
import Favard.AdjacentDualPrefix
import Favard.DualRowsShard2016
import Favard.DualRowsShard510
import Favard.DualRowsShard2006
import Favard.DualRowsShard2007

/-! A checked interval of the third ordinary cover. -/
noncomputable section
set_option maxHeartbeats 0
namespace Favard
open DualRows Set

theorem verifiedThirdOrdinary32To35 :
    exteriorRateBound (8185/8199) (30697/30743) := by
  apply exteriorRateBound_of_spatialInverseSquareBound
    (lo := (8185/16384)) (hi := (30697/61440))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro ε he he'
  let rows : Fin 4 → Template := ![row2016Sharded, row510Sharded, row2006Sharded, row2007Sharded]
  have hc : ∀ i, Checked (rows i) := by
    intro i
    fin_cases i
    · exact row2016Sharded_checked
    · exact row510Sharded_checked
    · exact row2006Sharded_checked
    · exact row2007Sharded_checked
  have h := normalizedCover rows hc (24555/16384) (30697/20480) (by
    intro u hu
    have hlow : (24555/16384) ≤ u := hu.1
    have hhigh : u ≤ (30697/20480) := hu.2
    have ha0 : (49110:ℝ)/32768 ≤ (24555/16384) := by norm_num
    have hlow0 : (49110:ℝ)/32768 ≤ u := ha0.trans hlow
    by_cases hnot0 : u ≤ (49111:ℝ)/32768
    · refine ⟨⟨0, by decide⟩, ?_, ?_⟩
      · change (49110:ℝ) ≤ (32768:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (32768:ℝ))).mp hlow0
      · change (32768:ℝ)*u ≤ (49111:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (32768:ℝ))).mp hnot0
    have ha1 : (34531:ℝ)/23040 ≤ (49111:ℝ)/32768 := by norm_num
    have hlow1 : (34531:ℝ)/23040 ≤ u := ha1.trans (lt_of_not_ge hnot0).le
    by_cases hnot1 : u ≤ (34532:ℝ)/23040
    · refine ⟨⟨1, by decide⟩, ?_, ?_⟩
      · change (34531:ℝ) ≤ (23040:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (23040:ℝ))).mp hlow1
      · change (23040:ℝ)*u ≤ (34532:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (23040:ℝ))).mp hnot1
    have ha2 : (30695:ℝ)/20480 ≤ (34532:ℝ)/23040 := by norm_num
    have hlow2 : (30695:ℝ)/20480 ≤ u := ha2.trans (lt_of_not_ge hnot1).le
    by_cases hnot2 : u ≤ (30696:ℝ)/20480
    · refine ⟨⟨2, by decide⟩, ?_, ?_⟩
      · change (30695:ℝ) ≤ (20480:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (20480:ℝ))).mp hlow2
      · change (20480:ℝ)*u ≤ (30696:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (20480:ℝ))).mp hnot2
    have ha3 : (30696:ℝ)/20480 ≤ (30696:ℝ)/20480 := by norm_num
    have hlow3 : (30696:ℝ)/20480 ≤ u := ha3.trans (lt_of_not_ge hnot2).le
    by_cases hnot3 : u ≤ (30697:ℝ)/20480
    · refine ⟨⟨3, by decide⟩, ?_, ?_⟩
      · change (30696:ℝ) ≤ (20480:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (20480:ℝ))).mp hlow3
      · change (20480:ℝ)*u ≤ (30697:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (20480:ℝ))).mp hnot3
    exact (hnot3 (hhigh.trans (by norm_num))).elim) he he'
  simpa only [show ((24555:ℝ)/16384)/3 = (8185:ℝ)/16384 by norm_num,
    show ((30697:ℝ)/20480)/3 = (30697:ℝ)/61440 by norm_num] using h

end Favard
