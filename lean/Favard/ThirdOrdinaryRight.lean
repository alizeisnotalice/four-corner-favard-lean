import Favard.ThirdRightCheapAdapter
import Favard.AdjacentDualPrefix
import Favard.DualRowsShard566

/-! A checked interval of the third ordinary cover. -/
noncomputable section
set_option maxHeartbeats 0
namespace Favard
open DualRows Set

theorem verifiedThirdOrdinaryRight :
    exteriorRateBound (1535/1537) (17269/17291) := by
  apply exteriorRateBound_of_spatialInverseSquareBound
    (lo := (1535/3072)) (hi := (17269/34560))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro ε he he'
  let rows : Fin 1 → Template := ![row566Sharded]
  have hc : ∀ i, Checked (rows i) := by
    intro i
    fin_cases i
    · exact row566Sharded_checked
  have h := normalizedCover rows hc (1535/1024) (17269/11520) (by
    intro u hu
    have hlow : (1535/1024) ≤ u := hu.1
    have hhigh : u ≤ (17269/11520) := hu.2
    have ha0 : (69075:ℝ)/46080 ≤ (1535/1024) := by norm_num
    have hlow0 : (69075:ℝ)/46080 ≤ u := ha0.trans hlow
    by_cases hnot0 : u ≤ (69076:ℝ)/46080
    · refine ⟨⟨0, by decide⟩, ?_, ?_⟩
      · change (69075:ℝ) ≤ (46080:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (46080:ℝ))).mp hlow0
      · change (46080:ℝ)*u ≤ (69076:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (46080:ℝ))).mp hnot0
    exact (hnot0 (hhigh.trans (by norm_num))).elim) he he'
  simpa only [show ((1535:ℝ)/1024)/3 = (1535:ℝ)/3072 by norm_num,
    show ((17269:ℝ)/11520)/3 = (17269:ℝ)/34560 by norm_num] using h

end Favard
