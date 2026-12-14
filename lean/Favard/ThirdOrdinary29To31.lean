import Favard.ThirdRightCheapAdapter
import Favard.AdjacentDualPrefix
import Favard.DualRowsShard2026
import Favard.DualRowsShard2014
import Favard.DualRowsShard2015

/-! A checked interval of the third ordinary cover. -/
noncomputable section
set_option maxHeartbeats 0
namespace Favard
open DualRows Set

theorem verifiedThirdOrdinary29To31 :
    exteriorRateBound (7673/7687) (8185/8199) := by
  apply exteriorRateBound_of_spatialInverseSquareBound
    (lo := (7673/15360)) (hi := (8185/16384))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro ε he he'
  let rows : Fin 3 → Template := ![row2026Sharded, row2014Sharded, row2015Sharded]
  have hc : ∀ i, Checked (rows i) := by
    intro i
    fin_cases i
    · exact row2026Sharded_checked
    · exact row2014Sharded_checked
    · exact row2015Sharded_checked
  have h := normalizedCover rows hc (7673/5120) (24555/16384) (by
    intro u hu
    have hlow : (7673/5120) ≤ u := hu.1
    have hhigh : u ≤ (24555/16384) := hu.2
    have ha0 : (61384:ℝ)/40960 ≤ (7673/5120) := by norm_num
    have hlow0 : (61384:ℝ)/40960 ≤ u := ha0.trans hlow
    by_cases hnot0 : u ≤ (61385:ℝ)/40960
    · refine ⟨⟨0, by decide⟩, ?_, ?_⟩
      · change (61384:ℝ) ≤ (40960:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (40960:ℝ))).mp hlow0
      · change (40960:ℝ)*u ≤ (61385:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (40960:ℝ))).mp hnot0
    have ha1 : (49108:ℝ)/32768 ≤ (61385:ℝ)/40960 := by norm_num
    have hlow1 : (49108:ℝ)/32768 ≤ u := ha1.trans (lt_of_not_ge hnot0).le
    by_cases hnot1 : u ≤ (49109:ℝ)/32768
    · refine ⟨⟨1, by decide⟩, ?_, ?_⟩
      · change (49108:ℝ) ≤ (32768:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (32768:ℝ))).mp hlow1
      · change (32768:ℝ)*u ≤ (49109:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (32768:ℝ))).mp hnot1
    have ha2 : (49109:ℝ)/32768 ≤ (49109:ℝ)/32768 := by norm_num
    have hlow2 : (49109:ℝ)/32768 ≤ u := ha2.trans (lt_of_not_ge hnot1).le
    by_cases hnot2 : u ≤ (49110:ℝ)/32768
    · refine ⟨⟨2, by decide⟩, ?_, ?_⟩
      · change (49109:ℝ) ≤ (32768:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (32768:ℝ))).mp hlow2
      · change (32768:ℝ)*u ≤ (49110:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (32768:ℝ))).mp hnot2
    exact (hnot2 (hhigh.trans (by norm_num))).elim) he he'
  simpa only [show ((7673:ℝ)/5120)/3 = (7673:ℝ)/15360 by norm_num,
    show ((24555:ℝ)/16384)/3 = (8185:ℝ)/16384 by norm_num] using h

end Favard
