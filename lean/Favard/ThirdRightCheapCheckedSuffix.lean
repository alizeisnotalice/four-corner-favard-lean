import Favard.ThirdRightCheapAdapter
import Favard.AdjacentDualPrefix
import Favard.DualRowsShard2039
import Favard.DualRowsShard596
import Favard.DualRowsShard597

/-! The checked suffix of the third ordinary cover. -/
noncomputable section
set_option maxHeartbeats 0
namespace Favard
open DualRows Set

theorem third_right_checked_regrid_suffix :
    exteriorRateBound (17269/17291) (27631/27665) := by
  apply exteriorRateBound_of_spatialInverseSquareBound
    (lo := (17269/34560)) (hi := (27631/55296))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro ε he he'
  let rows : Fin 3 → Template := ![row2039Sharded, row596Sharded, row597Sharded]
  have hc : ∀ i, Checked (rows i) := by
    intro i
    fin_cases i
    · exact row2039Sharded_checked
    · exact row596Sharded_checked
    · exact row597Sharded_checked
  have h := normalizedCover rows hc (17269/11520) (27631/18432) (by
    intro u hu
    have hlow : (17269/11520) ≤ u := hu.1
    have hhigh : u ≤ (27631/18432) := hu.2
    have ha0 : (82891:ℝ)/55296 ≤ (17269/11520) := by norm_num
    have hlow0 : (82891:ℝ)/55296 ≤ u := ha0.trans hlow
    by_cases hnot0 : u ≤ (82892:ℝ)/55296
    · refine ⟨⟨0, by decide⟩, ?_, ?_⟩
      · change (82891:ℝ) ≤ (55296:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (55296:ℝ))).mp hlow0
      · change (55296:ℝ)*u ≤ (82892:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (55296:ℝ))).mp hnot0
    have ha1 : (138153:ℝ)/92160 ≤ (82892:ℝ)/55296 := by norm_num
    have hlow1 : (138153:ℝ)/92160 ≤ u := ha1.trans (lt_of_not_ge hnot0).le
    by_cases hnot1 : u ≤ (138154:ℝ)/92160
    · refine ⟨⟨1, by decide⟩, ?_, ?_⟩
      · change (138153:ℝ) ≤ (92160:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (92160:ℝ))).mp hlow1
      · change (92160:ℝ)*u ≤ (138154:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (92160:ℝ))).mp hnot1
    have ha2 : (138154:ℝ)/92160 ≤ (138154:ℝ)/92160 := by norm_num
    have hlow2 : (138154:ℝ)/92160 ≤ u := ha2.trans (lt_of_not_ge hnot1).le
    by_cases hnot2 : u ≤ (138155:ℝ)/92160
    · refine ⟨⟨2, by decide⟩, ?_, ?_⟩
      · change (138154:ℝ) ≤ (92160:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (92160:ℝ))).mp hlow2
      · change (92160:ℝ)*u ≤ (138155:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (92160:ℝ))).mp hnot2
    exact (hnot2 (hhigh.trans (by norm_num))).elim) he he'
  simpa only [show ((17269:ℝ)/11520)/3 = (17269:ℝ)/34560 by norm_num,
    show ((27631:ℝ)/18432)/3 = (27631:ℝ)/55296 by norm_num] using h

end Favard
