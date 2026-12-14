import Favard.ThirdRightCheapAdapter
import Favard.AdjacentDualPrefix
import Favard.DualRowsShard2041
import Favard.DualRowsShard2033
import Favard.DualRowsShard2034
import Favard.DualRowsShard2035
import Favard.DualRowsShard2036
import Favard.DualRowsShard2037
import Favard.DualRowsShard544
import Favard.DualRowsShard2021
import Favard.DualRowsShard2022
import Favard.DualRowsShard2023
import Favard.DualRowsShard2024
import Favard.DualRowsShard2002
import Favard.DualRowsShard2017
import Favard.DualRowsShard2003
import Favard.DualRowsShard2004
import Favard.DualRowsShard2005
import Favard.DualRowsShard2011
import Favard.DualRowsShard2000
import Favard.DualRowsShard2012
import Favard.DualRowsShard2001
import Favard.DualRowsShard2018
import Favard.DualRowsShard2019
import Favard.DualRowsShard2020
import Favard.DualRowsShard552
import Favard.DualRowsShard553

/-! The checked prefix of the third ordinary cover. -/
noncomputable section
set_option maxHeartbeats 0
namespace Favard
open DualRows Set

theorem third_right_checked_regrid_prefix :
    exteriorRateBound (34507/34613) (69053/69187) := by
  apply exteriorRateBound_of_spatialInverseSquareBound
    (lo := (34507/69120)) (hi := (69053/138240))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro ε he he'
  let rows : Fin 25 → Template := ![row2041Sharded, row2033Sharded, row2034Sharded, row2035Sharded, row2036Sharded, row2037Sharded, row544Sharded, row2021Sharded, row2022Sharded, row2023Sharded, row2024Sharded, row2002Sharded, row2017Sharded, row2003Sharded, row2004Sharded, row2005Sharded, row2011Sharded, row2000Sharded, row2012Sharded, row2001Sharded, row2018Sharded, row2019Sharded, row2020Sharded, row552Sharded, row553Sharded]
  have hc : ∀ i, Checked (rows i) := by
    intro i
    fin_cases i
    · exact row2041Sharded_checked
    · exact row2033Sharded_checked
    · exact row2034Sharded_checked
    · exact row2035Sharded_checked
    · exact row2036Sharded_checked
    · exact row2037Sharded_checked
    · exact row544Sharded_checked
    · exact row2021Sharded_checked
    · exact row2022Sharded_checked
    · exact row2023Sharded_checked
    · exact row2024Sharded_checked
    · exact row2002Sharded_checked
    · exact row2017Sharded_checked
    · exact row2003Sharded_checked
    · exact row2004Sharded_checked
    · exact row2005Sharded_checked
    · exact row2011Sharded_checked
    · exact row2000Sharded_checked
    · exact row2012Sharded_checked
    · exact row2001Sharded_checked
    · exact row2018Sharded_checked
    · exact row2019Sharded_checked
    · exact row2020Sharded_checked
    · exact row552Sharded_checked
    · exact row553Sharded_checked
  have h := normalizedCover rows hc (34507/23040) (69053/46080) (by
    intro u hu
    have hlow : (34507/23040) ≤ u := hu.1
    have hhigh : u ≤ (69053/46080) := hu.2
    have ha0 : (138028:ℝ)/92160 ≤ (34507/23040) := by norm_num
    have hlow0 : (138028:ℝ)/92160 ≤ u := ha0.trans hlow
    by_cases hnot0 : u ≤ (138030:ℝ)/92160
    · refine ⟨⟨0, by decide⟩, ?_, ?_⟩
      · change (138028:ℝ) ≤ (92160:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (92160:ℝ))).mp hlow0
      · change (92160:ℝ)*u ≤ (138030:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (92160:ℝ))).mp hnot0
    have ha1 : (82818:ℝ)/55296 ≤ (138030:ℝ)/92160 := by norm_num
    have hlow1 : (82818:ℝ)/55296 ≤ u := ha1.trans (lt_of_not_ge hnot0).le
    by_cases hnot1 : u ≤ (82819:ℝ)/55296
    · refine ⟨⟨1, by decide⟩, ?_, ?_⟩
      · change (82818:ℝ) ≤ (55296:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (55296:ℝ))).mp hlow1
      · change (55296:ℝ)*u ≤ (82819:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (55296:ℝ))).mp hnot1
    have ha2 : (82819:ℝ)/55296 ≤ (82819:ℝ)/55296 := by norm_num
    have hlow2 : (82819:ℝ)/55296 ≤ u := ha2.trans (lt_of_not_ge hnot1).le
    by_cases hnot2 : u ≤ (82820:ℝ)/55296
    · refine ⟨⟨2, by decide⟩, ?_, ?_⟩
      · change (82819:ℝ) ≤ (55296:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (55296:ℝ))).mp hlow2
      · change (55296:ℝ)*u ≤ (82820:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (55296:ℝ))).mp hnot2
    have ha3 : (82820:ℝ)/55296 ≤ (82820:ℝ)/55296 := by norm_num
    have hlow3 : (82820:ℝ)/55296 ≤ u := ha3.trans (lt_of_not_ge hnot2).le
    by_cases hnot3 : u ≤ (82821:ℝ)/55296
    · refine ⟨⟨3, by decide⟩, ?_, ?_⟩
      · change (82820:ℝ) ≤ (55296:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (55296:ℝ))).mp hlow3
      · change (55296:ℝ)*u ≤ (82821:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (55296:ℝ))).mp hnot3
    have ha4 : (82821:ℝ)/55296 ≤ (82821:ℝ)/55296 := by norm_num
    have hlow4 : (82821:ℝ)/55296 ≤ u := ha4.trans (lt_of_not_ge hnot3).le
    by_cases hnot4 : u ≤ (82822:ℝ)/55296
    · refine ⟨⟨4, by decide⟩, ?_, ?_⟩
      · change (82821:ℝ) ≤ (55296:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (55296:ℝ))).mp hlow4
      · change (55296:ℝ)*u ≤ (82822:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (55296:ℝ))).mp hnot4
    have ha5 : (82822:ℝ)/55296 ≤ (82822:ℝ)/55296 := by norm_num
    have hlow5 : (82822:ℝ)/55296 ≤ u := ha5.trans (lt_of_not_ge hnot4).le
    by_cases hnot5 : u ≤ (82823:ℝ)/55296
    · refine ⟨⟨5, by decide⟩, ?_, ?_⟩
      · change (82822:ℝ) ≤ (55296:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (55296:ℝ))).mp hlow5
      · change (55296:ℝ)*u ≤ (82823:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (55296:ℝ))).mp hnot5
    have ha6 : (69019:ℝ)/46080 ≤ (82823:ℝ)/55296 := by norm_num
    have hlow6 : (69019:ℝ)/46080 ≤ u := ha6.trans (lt_of_not_ge hnot5).le
    by_cases hnot6 : u ≤ (69020:ℝ)/46080
    · refine ⟨⟨6, by decide⟩, ?_, ?_⟩
      · change (69019:ℝ) ≤ (46080:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (46080:ℝ))).mp hlow6
      · change (46080:ℝ)*u ≤ (69020:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (46080:ℝ))).mp hnot6
    have ha7 : (61351:ℝ)/40960 ≤ (69020:ℝ)/46080 := by norm_num
    have hlow7 : (61351:ℝ)/40960 ≤ u := ha7.trans (lt_of_not_ge hnot6).le
    by_cases hnot7 : u ≤ (61352:ℝ)/40960
    · refine ⟨⟨7, by decide⟩, ?_, ?_⟩
      · change (61351:ℝ) ≤ (40960:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (40960:ℝ))).mp hlow7
      · change (40960:ℝ)*u ≤ (61352:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (40960:ℝ))).mp hnot7
    have ha8 : (61352:ℝ)/40960 ≤ (61352:ℝ)/40960 := by norm_num
    have hlow8 : (61352:ℝ)/40960 ≤ u := ha8.trans (lt_of_not_ge hnot7).le
    by_cases hnot8 : u ≤ (61353:ℝ)/40960
    · refine ⟨⟨8, by decide⟩, ?_, ?_⟩
      · change (61352:ℝ) ≤ (40960:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (40960:ℝ))).mp hlow8
      · change (40960:ℝ)*u ≤ (61353:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (40960:ℝ))).mp hnot8
    have ha9 : (61353:ℝ)/40960 ≤ (61353:ℝ)/40960 := by norm_num
    have hlow9 : (61353:ℝ)/40960 ≤ u := ha9.trans (lt_of_not_ge hnot8).le
    by_cases hnot9 : u ≤ (61354:ℝ)/40960
    · refine ⟨⟨9, by decide⟩, ?_, ?_⟩
      · change (61353:ℝ) ≤ (40960:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (40960:ℝ))).mp hlow9
      · change (40960:ℝ)*u ≤ (61354:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (40960:ℝ))).mp hnot9
    have ha10 : (61354:ℝ)/40960 ≤ (61354:ℝ)/40960 := by norm_num
    have hlow10 : (61354:ℝ)/40960 ≤ u := ha10.trans (lt_of_not_ge hnot9).le
    by_cases hnot10 : u ≤ (61356:ℝ)/40960
    · refine ⟨⟨10, by decide⟩, ?_, ?_⟩
      · change (61354:ℝ) ≤ (40960:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (40960:ℝ))).mp hlow10
      · change (40960:ℝ)*u ≤ (61356:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (40960:ℝ))).mp hnot10
    have ha11 : (30678:ℝ)/20480 ≤ (61356:ℝ)/40960 := by norm_num
    have hlow11 : (30678:ℝ)/20480 ≤ u := ha11.trans (lt_of_not_ge hnot10).le
    by_cases hnot11 : u ≤ (30679:ℝ)/20480
    · refine ⟨⟨11, by decide⟩, ?_, ?_⟩
      · change (30678:ℝ) ≤ (20480:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (20480:ℝ))).mp hlow11
      · change (20480:ℝ)*u ≤ (30679:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (20480:ℝ))).mp hnot11
    have ha12 : (55222:ℝ)/36864 ≤ (30679:ℝ)/20480 := by norm_num
    have hlow12 : (55222:ℝ)/36864 ≤ u := ha12.trans (lt_of_not_ge hnot11).le
    by_cases hnot12 : u ≤ (55224:ℝ)/36864
    · refine ⟨⟨12, by decide⟩, ?_, ?_⟩
      · change (55222:ℝ) ≤ (36864:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (36864:ℝ))).mp hlow12
      · change (36864:ℝ)*u ≤ (55224:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (36864:ℝ))).mp hnot12
    have ha13 : (30680:ℝ)/20480 ≤ (55224:ℝ)/36864 := by norm_num
    have hlow13 : (30680:ℝ)/20480 ≤ u := ha13.trans (lt_of_not_ge hnot12).le
    by_cases hnot13 : u ≤ (30681:ℝ)/20480
    · refine ⟨⟨13, by decide⟩, ?_, ?_⟩
      · change (30680:ℝ) ≤ (20480:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (20480:ℝ))).mp hlow13
      · change (20480:ℝ)*u ≤ (30681:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (20480:ℝ))).mp hnot13
    have ha14 : (30681:ℝ)/20480 ≤ (30681:ℝ)/20480 := by norm_num
    have hlow14 : (30681:ℝ)/20480 ≤ u := ha14.trans (lt_of_not_ge hnot13).le
    by_cases hnot14 : u ≤ (30682:ℝ)/20480
    · refine ⟨⟨14, by decide⟩, ?_, ?_⟩
      · change (30681:ℝ) ≤ (20480:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (20480:ℝ))).mp hlow14
      · change (20480:ℝ)*u ≤ (30682:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (20480:ℝ))).mp hnot14
    have ha15 : (30682:ℝ)/20480 ≤ (30682:ℝ)/20480 := by norm_num
    have hlow15 : (30682:ℝ)/20480 ≤ u := ha15.trans (lt_of_not_ge hnot14).le
    by_cases hnot15 : u ≤ (30683:ℝ)/20480
    · refine ⟨⟨15, by decide⟩, ?_, ?_⟩
      · change (30682:ℝ) ≤ (20480:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (20480:ℝ))).mp hlow15
      · change (20480:ℝ)*u ≤ (30683:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (20480:ℝ))).mp hnot15
    have ha16 : (41422:ℝ)/27648 ≤ (30683:ℝ)/20480 := by norm_num
    have hlow16 : (41422:ℝ)/27648 ≤ u := ha16.trans (lt_of_not_ge hnot15).le
    by_cases hnot16 : u ≤ (41424:ℝ)/27648
    · refine ⟨⟨16, by decide⟩, ?_, ?_⟩
      · change (41422:ℝ) ≤ (27648:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (27648:ℝ))).mp hlow16
      · change (27648:ℝ)*u ≤ (41424:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (27648:ℝ))).mp hnot16
    have ha17 : (27616:ℝ)/18432 ≤ (41424:ℝ)/27648 := by norm_num
    have hlow17 : (27616:ℝ)/18432 ≤ u := ha17.trans (lt_of_not_ge hnot16).le
    by_cases hnot17 : u ≤ (27617:ℝ)/18432
    · refine ⟨⟨17, by decide⟩, ?_, ?_⟩
      · change (27616:ℝ) ≤ (18432:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (18432:ℝ))).mp hlow17
      · change (18432:ℝ)*u ≤ (27617:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (18432:ℝ))).mp hnot17
    have ha18 : (46028:ℝ)/30720 ≤ (27617:ℝ)/18432 := by norm_num
    have hlow18 : (46028:ℝ)/30720 ≤ u := ha18.trans (lt_of_not_ge hnot17).le
    by_cases hnot18 : u ≤ (46030:ℝ)/30720
    · refine ⟨⟨18, by decide⟩, ?_, ?_⟩
      · change (46028:ℝ) ≤ (30720:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (30720:ℝ))).mp hlow18
      · change (30720:ℝ)*u ≤ (46030:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (30720:ℝ))).mp hnot18
    have ha19 : (27618:ℝ)/18432 ≤ (46030:ℝ)/30720 := by norm_num
    have hlow19 : (27618:ℝ)/18432 ≤ u := ha19.trans (lt_of_not_ge hnot18).le
    by_cases hnot19 : u ≤ (27619:ℝ)/18432
    · refine ⟨⟨19, by decide⟩, ?_, ?_⟩
      · change (27618:ℝ) ≤ (18432:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (18432:ℝ))).mp hlow19
      · change (18432:ℝ)*u ≤ (27619:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (18432:ℝ))).mp hnot19
    have ha20 : (55238:ℝ)/36864 ≤ (27619:ℝ)/18432 := by norm_num
    have hlow20 : (55238:ℝ)/36864 ≤ u := ha20.trans (lt_of_not_ge hnot19).le
    by_cases hnot20 : u ≤ (55239:ℝ)/36864
    · refine ⟨⟨20, by decide⟩, ?_, ?_⟩
      · change (55238:ℝ) ≤ (36864:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (36864:ℝ))).mp hlow20
      · change (36864:ℝ)*u ≤ (55239:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (36864:ℝ))).mp hnot20
    have ha21 : (55239:ℝ)/36864 ≤ (55239:ℝ)/36864 := by norm_num
    have hlow21 : (55239:ℝ)/36864 ≤ u := ha21.trans (lt_of_not_ge hnot20).le
    by_cases hnot21 : u ≤ (55240:ℝ)/36864
    · refine ⟨⟨21, by decide⟩, ?_, ?_⟩
      · change (55239:ℝ) ≤ (36864:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (36864:ℝ))).mp hlow21
      · change (36864:ℝ)*u ≤ (55240:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (36864:ℝ))).mp hnot21
    have ha22 : (55240:ℝ)/36864 ≤ (55240:ℝ)/36864 := by norm_num
    have hlow22 : (55240:ℝ)/36864 ≤ u := ha22.trans (lt_of_not_ge hnot21).le
    by_cases hnot22 : u ≤ (55241:ℝ)/36864
    · refine ⟨⟨22, by decide⟩, ?_, ?_⟩
      · change (55240:ℝ) ≤ (36864:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (36864:ℝ))).mp hlow22
      · change (36864:ℝ)*u ≤ (55241:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (36864:ℝ))).mp hnot22
    have ha23 : (69051:ℝ)/46080 ≤ (55241:ℝ)/36864 := by norm_num
    have hlow23 : (69051:ℝ)/46080 ≤ u := ha23.trans (lt_of_not_ge hnot22).le
    by_cases hnot23 : u ≤ (69052:ℝ)/46080
    · refine ⟨⟨23, by decide⟩, ?_, ?_⟩
      · change (69051:ℝ) ≤ (46080:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (46080:ℝ))).mp hlow23
      · change (46080:ℝ)*u ≤ (69052:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (46080:ℝ))).mp hnot23
    have ha24 : (69052:ℝ)/46080 ≤ (69052:ℝ)/46080 := by norm_num
    have hlow24 : (69052:ℝ)/46080 ≤ u := ha24.trans (lt_of_not_ge hnot23).le
    by_cases hnot24 : u ≤ (69053:ℝ)/46080
    · refine ⟨⟨24, by decide⟩, ?_, ?_⟩
      · change (69052:ℝ) ≤ (46080:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (46080:ℝ))).mp hlow24
      · change (46080:ℝ)*u ≤ (69053:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (46080:ℝ))).mp hnot24
    exact (hnot24 (hhigh.trans (by norm_num))).elim) he he'
  simpa only [show ((34507:ℝ)/23040)/3 = (34507:ℝ)/69120 by norm_num,
    show ((69053:ℝ)/46080)/3 = (69053:ℝ)/138240 by norm_num] using h

end Favard
