import Favard.ThirdRightCheapAdapter
import Favard.AdjacentDualPrefix
import Favard.DualRowsShard478
import Favard.DualRowsShard3012
import Favard.DualRowsShard3013
import Favard.DualRowsShard3010
import Favard.DualRowsShard3011
import Favard.DualRowsShard3014
import Favard.DualRowsShard3000
import Favard.DualRowsShard3001
import Favard.DualRowsShard3055
import Favard.DualRowsShard3056
import Favard.DualRowsShard3057
import Favard.DualRowsShard3026
import Favard.DualRowsShard3020
import Favard.DualRowsShard3021
import Favard.DualRowsShard3042
import Favard.DualRowsShard3043
import Favard.DualRowsShard3044
import Favard.DualRowsShard3051
import Favard.DualRowsShard435
import Favard.DualRowsShard436
import Favard.DualRowsShard437
import Favard.DualRowsShard438
import Favard.DualRowsShard439
import Favard.DualRowsShard440
import Favard.DualRowsShard3058
import Favard.DualRowsShard3059
import Favard.DualRowsShard3045
import Favard.DualRowsShard3060
import Favard.DualRowsShard3052
import Favard.DualRowsShard3046
import Favard.DualRowsShard3027
import Favard.DualRowsShard3036
import Favard.DualRowsShard3022
import Favard.DualRowsShard3032
import Favard.DualRowsShard3039
import Favard.DualRowsShard3040
import Favard.DualRowsShard398
import Favard.DualRowsShard399
import Favard.DualRowsShard3047
import Favard.DualRowsShard3033
import Favard.DualRowsShard3034
import Favard.DualRowsShard3035
import Favard.DualRowsShard3023
import Favard.DualRowsShard3024
import Favard.DualRowsShard3025
import Favard.DualRowsShard3048
import Favard.DualRowsShard3049
import Favard.DualRowsShard3050
import Favard.DualRowsShard3053
import Favard.DualRowsShard449

/-! The checked prefix of the mixed middle ordinary cover. -/
noncomputable section
set_option maxHeartbeats 0
namespace Favard
open DualRows Set

theorem middle14_mixed_checked_prefix :
    exteriorRateBound (11431/11609) (431/433) := by
  apply exteriorRateBound_of_spatialInverseSquareBound
    (lo := (11431/23040)) (hi := (431/864))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro ε he he'
  let rows : Fin 50 → Template := ![row478Sharded, row3012Sharded, row3013Sharded, row3010Sharded, row3011Sharded, row3014Sharded, row3000Sharded, row3001Sharded, row3055Sharded, row3056Sharded, row3057Sharded, row3026Sharded, row3020Sharded, row3021Sharded, row3042Sharded, row3043Sharded, row3044Sharded, row3051Sharded, row435Sharded, row436Sharded, row437Sharded, row438Sharded, row439Sharded, row440Sharded, row3058Sharded, row3059Sharded, row3045Sharded, row3060Sharded, row3052Sharded, row3046Sharded, row3027Sharded, row3036Sharded, row3022Sharded, row3032Sharded, row3039Sharded, row3040Sharded, row398Sharded, row399Sharded, row3047Sharded, row3033Sharded, row3034Sharded, row3035Sharded, row3023Sharded, row3024Sharded, row3025Sharded, row3048Sharded, row3049Sharded, row3050Sharded, row3053Sharded, row449Sharded]
  have hc : ∀ i, Checked (rows i) := by
    intro i
    fin_cases i
    · exact row478Sharded_checked
    · exact row3012Sharded_checked
    · exact row3013Sharded_checked
    · exact row3010Sharded_checked
    · exact row3011Sharded_checked
    · exact row3014Sharded_checked
    · exact row3000Sharded_checked
    · exact row3001Sharded_checked
    · exact row3055Sharded_checked
    · exact row3056Sharded_checked
    · exact row3057Sharded_checked
    · exact row3026Sharded_checked
    · exact row3020Sharded_checked
    · exact row3021Sharded_checked
    · exact row3042Sharded_checked
    · exact row3043Sharded_checked
    · exact row3044Sharded_checked
    · exact row3051Sharded_checked
    · exact row435Sharded_checked
    · exact row436Sharded_checked
    · exact row437Sharded_checked
    · exact row438Sharded_checked
    · exact row439Sharded_checked
    · exact row440Sharded_checked
    · exact row3058Sharded_checked
    · exact row3059Sharded_checked
    · exact row3045Sharded_checked
    · exact row3060Sharded_checked
    · exact row3052Sharded_checked
    · exact row3046Sharded_checked
    · exact row3027Sharded_checked
    · exact row3036Sharded_checked
    · exact row3022Sharded_checked
    · exact row3032Sharded_checked
    · exact row3039Sharded_checked
    · exact row3040Sharded_checked
    · exact row398Sharded_checked
    · exact row399Sharded_checked
    · exact row3047Sharded_checked
    · exact row3033Sharded_checked
    · exact row3034Sharded_checked
    · exact row3035Sharded_checked
    · exact row3023Sharded_checked
    · exact row3024Sharded_checked
    · exact row3025Sharded_checked
    · exact row3048Sharded_checked
    · exact row3049Sharded_checked
    · exact row3050Sharded_checked
    · exact row3053Sharded_checked
    · exact row449Sharded_checked
  have h := normalizedCover rows hc (11431/7680) (431/288) (by
    intro u hu
    have hlow : (11431/7680) ≤ u := hu.1
    have hhigh : u ≤ (431/288) := hu.2
    have ha0 : (34293:ℝ)/23040 ≤ (11431/7680) := by norm_num
    have hlow0 : (34293:ℝ)/23040 ≤ u := ha0.trans hlow
    by_cases hnot0 : u ≤ (34294:ℝ)/23040
    · refine ⟨⟨0, by decide⟩, ?_, ?_⟩
      · change (34293:ℝ) ≤ (23040:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (23040:ℝ))).mp hlow0
      · change (23040:ℝ)*u ≤ (34294:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (23040:ℝ))).mp hnot0
    have ha1 : (27435:ℝ)/18432 ≤ (34294:ℝ)/23040 := by norm_num
    have hlow1 : (27435:ℝ)/18432 ≤ u := ha1.trans (lt_of_not_ge hnot0).le
    by_cases hnot1 : u ≤ (27436:ℝ)/18432
    · refine ⟨⟨1, by decide⟩, ?_, ?_⟩
      · change (27435:ℝ) ≤ (18432:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (18432:ℝ))).mp hlow1
      · change (18432:ℝ)*u ≤ (27436:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (18432:ℝ))).mp hnot1
    have ha2 : (27436:ℝ)/18432 ≤ (27436:ℝ)/18432 := by norm_num
    have hlow2 : (27436:ℝ)/18432 ≤ u := ha2.trans (lt_of_not_ge hnot1).le
    by_cases hnot2 : u ≤ (27437:ℝ)/18432
    · refine ⟨⟨2, by decide⟩, ?_, ?_⟩
      · change (27436:ℝ) ≤ (18432:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (18432:ℝ))).mp hlow2
      · change (18432:ℝ)*u ≤ (27437:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (18432:ℝ))).mp hnot2
    have ha3 : (22864:ℝ)/15360 ≤ (27437:ℝ)/18432 := by norm_num
    have hlow3 : (22864:ℝ)/15360 ≤ u := ha3.trans (lt_of_not_ge hnot2).le
    by_cases hnot3 : u ≤ (22865:ℝ)/15360
    · refine ⟨⟨3, by decide⟩, ?_, ?_⟩
      · change (22864:ℝ) ≤ (15360:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (15360:ℝ))).mp hlow3
      · change (15360:ℝ)*u ≤ (22865:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (15360:ℝ))).mp hnot3
    have ha4 : (22865:ℝ)/15360 ≤ (22865:ℝ)/15360 := by norm_num
    have hlow4 : (22865:ℝ)/15360 ≤ u := ha4.trans (lt_of_not_ge hnot3).le
    by_cases hnot4 : u ≤ (22866:ℝ)/15360
    · refine ⟨⟨4, by decide⟩, ?_, ?_⟩
      · change (22865:ℝ) ≤ (15360:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (15360:ℝ))).mp hlow4
      · change (15360:ℝ)*u ≤ (22866:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (15360:ℝ))).mp hnot4
    have ha5 : (30488:ℝ)/20480 ≤ (22866:ℝ)/15360 := by norm_num
    have hlow5 : (30488:ℝ)/20480 ≤ u := ha5.trans (lt_of_not_ge hnot4).le
    by_cases hnot5 : u ≤ (30490:ℝ)/20480
    · refine ⟨⟨5, by decide⟩, ?_, ?_⟩
      · change (30488:ℝ) ≤ (20480:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (20480:ℝ))).mp hlow5
      · change (20480:ℝ)*u ≤ (30490:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (20480:ℝ))).mp hnot5
    have ha6 : (18294:ℝ)/12288 ≤ (30490:ℝ)/20480 := by norm_num
    have hlow6 : (18294:ℝ)/12288 ≤ u := ha6.trans (lt_of_not_ge hnot5).le
    by_cases hnot6 : u ≤ (18295:ℝ)/12288
    · refine ⟨⟨6, by decide⟩, ?_, ?_⟩
      · change (18294:ℝ) ≤ (12288:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (12288:ℝ))).mp hlow6
      · change (12288:ℝ)*u ≤ (18295:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (12288:ℝ))).mp hnot6
    have ha7 : (18295:ℝ)/12288 ≤ (18295:ℝ)/12288 := by norm_num
    have hlow7 : (18295:ℝ)/12288 ≤ u := ha7.trans (lt_of_not_ge hnot6).le
    by_cases hnot7 : u ≤ (18296:ℝ)/12288
    · refine ⟨⟨7, by decide⟩, ?_, ?_⟩
      · change (18295:ℝ) ≤ (12288:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (12288:ℝ))).mp hlow7
      · change (12288:ℝ)*u ≤ (18296:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (12288:ℝ))).mp hnot7
    have ha8 : (13722:ℝ)/9216 ≤ (18296:ℝ)/12288 := by norm_num
    have hlow8 : (13722:ℝ)/9216 ≤ u := ha8.trans (lt_of_not_ge hnot7).le
    by_cases hnot8 : u ≤ (13723:ℝ)/9216
    · refine ⟨⟨8, by decide⟩, ?_, ?_⟩
      · change (13722:ℝ) ≤ (9216:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (9216:ℝ))).mp hlow8
      · change (9216:ℝ)*u ≤ (13723:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (9216:ℝ))).mp hnot8
    have ha9 : (13723:ℝ)/9216 ≤ (13723:ℝ)/9216 := by norm_num
    have hlow9 : (13723:ℝ)/9216 ≤ u := ha9.trans (lt_of_not_ge hnot8).le
    by_cases hnot9 : u ≤ (13724:ℝ)/9216
    · refine ⟨⟨9, by decide⟩, ?_, ?_⟩
      · change (13723:ℝ) ≤ (9216:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (9216:ℝ))).mp hlow9
      · change (9216:ℝ)*u ≤ (13724:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (9216:ℝ))).mp hnot9
    have ha10 : (13724:ℝ)/9216 ≤ (13724:ℝ)/9216 := by norm_num
    have hlow10 : (13724:ℝ)/9216 ≤ u := ha10.trans (lt_of_not_ge hnot9).le
    by_cases hnot10 : u ≤ (13726:ℝ)/9216
    · refine ⟨⟨10, by decide⟩, ?_, ?_⟩
      · change (13724:ℝ) ≤ (9216:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (9216:ℝ))).mp hlow10
      · change (9216:ℝ)*u ≤ (13726:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (9216:ℝ))).mp hnot10
    have ha11 : (6863:ℝ)/4608 ≤ (13726:ℝ)/9216 := by norm_num
    have hlow11 : (6863:ℝ)/4608 ≤ u := ha11.trans (lt_of_not_ge hnot10).le
    by_cases hnot11 : u ≤ (6864:ℝ)/4608
    · refine ⟨⟨11, by decide⟩, ?_, ?_⟩
      · change (6863:ℝ) ≤ (4608:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (4608:ℝ))).mp hlow11
      · change (4608:ℝ)*u ≤ (6864:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (4608:ℝ))).mp hnot11
    have ha12 : (5720:ℝ)/3840 ≤ (6864:ℝ)/4608 := by norm_num
    have hlow12 : (5720:ℝ)/3840 ≤ u := ha12.trans (lt_of_not_ge hnot11).le
    by_cases hnot12 : u ≤ (5721:ℝ)/3840
    · refine ⟨⟨12, by decide⟩, ?_, ?_⟩
      · change (5720:ℝ) ≤ (3840:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (3840:ℝ))).mp hlow12
      · change (3840:ℝ)*u ≤ (5721:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (3840:ℝ))).mp hnot12
    have ha13 : (5721:ℝ)/3840 ≤ (5721:ℝ)/3840 := by norm_num
    have hlow13 : (5721:ℝ)/3840 ≤ u := ha13.trans (lt_of_not_ge hnot12).le
    by_cases hnot13 : u ≤ (5722:ℝ)/3840
    · refine ⟨⟨13, by decide⟩, ?_, ?_⟩
      · change (5721:ℝ) ≤ (3840:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (3840:ℝ))).mp hlow13
      · change (3840:ℝ)*u ≤ (5722:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (3840:ℝ))).mp hnot13
    have ha14 : (11444:ℝ)/7680 ≤ (5722:ℝ)/3840 := by norm_num
    have hlow14 : (11444:ℝ)/7680 ≤ u := ha14.trans (lt_of_not_ge hnot13).le
    by_cases hnot14 : u ≤ (11446:ℝ)/7680
    · refine ⟨⟨14, by decide⟩, ?_, ?_⟩
      · change (11444:ℝ) ≤ (7680:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (7680:ℝ))).mp hlow14
      · change (7680:ℝ)*u ≤ (11446:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (7680:ℝ))).mp hnot14
    have ha15 : (11446:ℝ)/7680 ≤ (11446:ℝ)/7680 := by norm_num
    have hlow15 : (11446:ℝ)/7680 ≤ u := ha15.trans (lt_of_not_ge hnot14).le
    by_cases hnot15 : u ≤ (11447:ℝ)/7680
    · refine ⟨⟨15, by decide⟩, ?_, ?_⟩
      · change (11446:ℝ) ≤ (7680:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (7680:ℝ))).mp hlow15
      · change (7680:ℝ)*u ≤ (11447:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (7680:ℝ))).mp hnot15
    have ha16 : (11447:ℝ)/7680 ≤ (11447:ℝ)/7680 := by norm_num
    have hlow16 : (11447:ℝ)/7680 ≤ u := ha16.trans (lt_of_not_ge hnot15).le
    by_cases hnot16 : u ≤ (11448:ℝ)/7680
    · refine ⟨⟨16, by decide⟩, ?_, ?_⟩
      · change (11447:ℝ) ≤ (7680:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (7680:ℝ))).mp hlow16
      · change (7680:ℝ)*u ≤ (11448:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (7680:ℝ))).mp hnot16
    have ha17 : (12211:ℝ)/8192 ≤ (11448:ℝ)/7680 := by norm_num
    have hlow17 : (12211:ℝ)/8192 ≤ u := ha17.trans (lt_of_not_ge hnot16).le
    by_cases hnot17 : u ≤ (12212:ℝ)/8192
    · refine ⟨⟨17, by decide⟩, ?_, ?_⟩
      · change (12211:ℝ) ≤ (8192:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (8192:ℝ))).mp hlow17
      · change (8192:ℝ)*u ≤ (12212:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (8192:ℝ))).mp hnot17
    have ha18 : (17173:ℝ)/11520 ≤ (12212:ℝ)/8192 := by norm_num
    have hlow18 : (17173:ℝ)/11520 ≤ u := ha18.trans (lt_of_not_ge hnot17).le
    by_cases hnot18 : u ≤ (17174:ℝ)/11520
    · refine ⟨⟨18, by decide⟩, ?_, ?_⟩
      · change (17173:ℝ) ≤ (11520:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (11520:ℝ))).mp hlow18
      · change (11520:ℝ)*u ≤ (17174:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (11520:ℝ))).mp hnot18
    have ha19 : (17174:ℝ)/11520 ≤ (17174:ℝ)/11520 := by norm_num
    have hlow19 : (17174:ℝ)/11520 ≤ u := ha19.trans (lt_of_not_ge hnot18).le
    by_cases hnot19 : u ≤ (17175:ℝ)/11520
    · refine ⟨⟨19, by decide⟩, ?_, ?_⟩
      · change (17174:ℝ) ≤ (11520:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (11520:ℝ))).mp hlow19
      · change (11520:ℝ)*u ≤ (17175:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (11520:ℝ))).mp hnot19
    have ha20 : (17175:ℝ)/11520 ≤ (17175:ℝ)/11520 := by norm_num
    have hlow20 : (17175:ℝ)/11520 ≤ u := ha20.trans (lt_of_not_ge hnot19).le
    by_cases hnot20 : u ≤ (17176:ℝ)/11520
    · refine ⟨⟨20, by decide⟩, ?_, ?_⟩
      · change (17175:ℝ) ≤ (11520:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (11520:ℝ))).mp hlow20
      · change (11520:ℝ)*u ≤ (17176:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (11520:ℝ))).mp hnot20
    have ha21 : (17176:ℝ)/11520 ≤ (17176:ℝ)/11520 := by norm_num
    have hlow21 : (17176:ℝ)/11520 ≤ u := ha21.trans (lt_of_not_ge hnot20).le
    by_cases hnot21 : u ≤ (17177:ℝ)/11520
    · refine ⟨⟨21, by decide⟩, ?_, ?_⟩
      · change (17176:ℝ) ≤ (11520:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (11520:ℝ))).mp hlow21
      · change (11520:ℝ)*u ≤ (17177:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (11520:ℝ))).mp hnot21
    have ha22 : (17177:ℝ)/11520 ≤ (17177:ℝ)/11520 := by norm_num
    have hlow22 : (17177:ℝ)/11520 ≤ u := ha22.trans (lt_of_not_ge hnot21).le
    by_cases hnot22 : u ≤ (17178:ℝ)/11520
    · refine ⟨⟨22, by decide⟩, ?_, ?_⟩
      · change (17177:ℝ) ≤ (11520:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (11520:ℝ))).mp hlow22
      · change (11520:ℝ)*u ≤ (17178:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (11520:ℝ))).mp hnot22
    have ha23 : (17178:ℝ)/11520 ≤ (17178:ℝ)/11520 := by norm_num
    have hlow23 : (17178:ℝ)/11520 ≤ u := ha23.trans (lt_of_not_ge hnot22).le
    by_cases hnot23 : u ≤ (17179:ℝ)/11520
    · refine ⟨⟨23, by decide⟩, ?_, ?_⟩
      · change (17178:ℝ) ≤ (11520:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (11520:ℝ))).mp hlow23
      · change (11520:ℝ)*u ≤ (17179:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (11520:ℝ))).mp hnot23
    have ha24 : (13743:ℝ)/9216 ≤ (17179:ℝ)/11520 := by norm_num
    have hlow24 : (13743:ℝ)/9216 ≤ u := ha24.trans (lt_of_not_ge hnot23).le
    by_cases hnot24 : u ≤ (13744:ℝ)/9216
    · refine ⟨⟨24, by decide⟩, ?_, ?_⟩
      · change (13743:ℝ) ≤ (9216:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (9216:ℝ))).mp hlow24
      · change (9216:ℝ)*u ≤ (13744:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (9216:ℝ))).mp hnot24
    have ha25 : (13744:ℝ)/9216 ≤ (13744:ℝ)/9216 := by norm_num
    have hlow25 : (13744:ℝ)/9216 ≤ u := ha25.trans (lt_of_not_ge hnot24).le
    by_cases hnot25 : u ≤ (13745:ℝ)/9216
    · refine ⟨⟨25, by decide⟩, ?_, ?_⟩
      · change (13744:ℝ) ≤ (9216:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (9216:ℝ))).mp hlow25
      · change (9216:ℝ)*u ≤ (13745:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (9216:ℝ))).mp hnot25
    have ha26 : (11454:ℝ)/7680 ≤ (13745:ℝ)/9216 := by norm_num
    have hlow26 : (11454:ℝ)/7680 ≤ u := ha26.trans (lt_of_not_ge hnot25).le
    by_cases hnot26 : u ≤ (11455:ℝ)/7680
    · refine ⟨⟨26, by decide⟩, ?_, ?_⟩
      · change (11454:ℝ) ≤ (7680:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (7680:ℝ))).mp hlow26
      · change (7680:ℝ)*u ≤ (11455:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (7680:ℝ))).mp hnot26
    have ha27 : (13746:ℝ)/9216 ≤ (11455:ℝ)/7680 := by norm_num
    have hlow27 : (13746:ℝ)/9216 ≤ u := ha27.trans (lt_of_not_ge hnot26).le
    by_cases hnot27 : u ≤ (13748:ℝ)/9216
    · refine ⟨⟨27, by decide⟩, ?_, ?_⟩
      · change (13746:ℝ) ≤ (9216:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (9216:ℝ))).mp hlow27
      · change (9216:ℝ)*u ≤ (13748:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (9216:ℝ))).mp hnot27
    have ha28 : (12220:ℝ)/8192 ≤ (13748:ℝ)/9216 := by norm_num
    have hlow28 : (12220:ℝ)/8192 ≤ u := ha28.trans (lt_of_not_ge hnot27).le
    by_cases hnot28 : u ≤ (12222:ℝ)/8192
    · refine ⟨⟨28, by decide⟩, ?_, ?_⟩
      · change (12220:ℝ) ≤ (8192:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (8192:ℝ))).mp hlow28
      · change (8192:ℝ)*u ≤ (12222:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (8192:ℝ))).mp hnot28
    have ha29 : (11458:ℝ)/7680 ≤ (12222:ℝ)/8192 := by norm_num
    have hlow29 : (11458:ℝ)/7680 ≤ u := ha29.trans (lt_of_not_ge hnot28).le
    by_cases hnot29 : u ≤ (11460:ℝ)/7680
    · refine ⟨⟨29, by decide⟩, ?_, ?_⟩
      · change (11458:ℝ) ≤ (7680:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (7680:ℝ))).mp hlow29
      · change (7680:ℝ)*u ≤ (11460:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (7680:ℝ))).mp hnot29
    have ha30 : (6876:ℝ)/4608 ≤ (11460:ℝ)/7680 := by norm_num
    have hlow30 : (6876:ℝ)/4608 ≤ u := ha30.trans (lt_of_not_ge hnot29).le
    by_cases hnot30 : u ≤ (6877:ℝ)/4608
    · refine ⟨⟨30, by decide⟩, ?_, ?_⟩
      · change (6876:ℝ) ≤ (4608:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (4608:ℝ))).mp hlow30
      · change (4608:ℝ)*u ≤ (6877:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (4608:ℝ))).mp hnot30
    have ha31 : (8596:ℝ)/5760 ≤ (6877:ℝ)/4608 := by norm_num
    have hlow31 : (8596:ℝ)/5760 ≤ u := ha31.trans (lt_of_not_ge hnot30).le
    by_cases hnot31 : u ≤ (8598:ℝ)/5760
    · refine ⟨⟨31, by decide⟩, ?_, ?_⟩
      · change (8596:ℝ) ≤ (5760:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (5760:ℝ))).mp hlow31
      · change (5760:ℝ)*u ≤ (8598:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (5760:ℝ))).mp hnot31
    have ha32 : (5732:ℝ)/3840 ≤ (8598:ℝ)/5760 := by norm_num
    have hlow32 : (5732:ℝ)/3840 ≤ u := ha32.trans (lt_of_not_ge hnot31).le
    by_cases hnot32 : u ≤ (5733:ℝ)/3840
    · refine ⟨⟨32, by decide⟩, ?_, ?_⟩
      · change (5732:ℝ) ≤ (3840:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (3840:ℝ))).mp hlow32
      · change (3840:ℝ)*u ≤ (5733:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (3840:ℝ))).mp hnot32
    have ha33 : (7644:ℝ)/5120 ≤ (5733:ℝ)/3840 := by norm_num
    have hlow33 : (7644:ℝ)/5120 ≤ u := ha33.trans (lt_of_not_ge hnot32).le
    by_cases hnot33 : u ≤ (7646:ℝ)/5120
    · refine ⟨⟨33, by decide⟩, ?_, ?_⟩
      · change (7644:ℝ) ≤ (5120:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (5120:ℝ))).mp hlow33
      · change (5120:ℝ)*u ≤ (7646:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (5120:ℝ))).mp hnot33
    have ha34 : (10322:ℝ)/6912 ≤ (7646:ℝ)/5120 := by norm_num
    have hlow34 : (10322:ℝ)/6912 ≤ u := ha34.trans (lt_of_not_ge hnot33).le
    by_cases hnot34 : u ≤ (10324:ℝ)/6912
    · refine ⟨⟨34, by decide⟩, ?_, ?_⟩
      · change (10322:ℝ) ≤ (6912:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (6912:ℝ))).mp hlow34
      · change (6912:ℝ)*u ≤ (10324:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (6912:ℝ))).mp hnot34
    have ha35 : (10324:ℝ)/6912 ≤ (10324:ℝ)/6912 := by norm_num
    have hlow35 : (10324:ℝ)/6912 ≤ u := ha35.trans (lt_of_not_ge hnot34).le
    by_cases hnot35 : u ≤ (10326:ℝ)/6912
    · refine ⟨⟨35, by decide⟩, ?_, ?_⟩
      · change (10324:ℝ) ≤ (6912:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (6912:ℝ))).mp hlow35
      · change (6912:ℝ)*u ≤ (10326:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (6912:ℝ))).mp hnot35
    have ha36 : (8605:ℝ)/5760 ≤ (10326:ℝ)/6912 := by norm_num
    have hlow36 : (8605:ℝ)/5760 ≤ u := ha36.trans (lt_of_not_ge hnot35).le
    by_cases hnot36 : u ≤ (8606:ℝ)/5760
    · refine ⟨⟨36, by decide⟩, ?_, ?_⟩
      · change (8605:ℝ) ≤ (5760:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (5760:ℝ))).mp hlow36
      · change (5760:ℝ)*u ≤ (8606:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (5760:ℝ))).mp hnot36
    have ha37 : (8606:ℝ)/5760 ≤ (8606:ℝ)/5760 := by norm_num
    have hlow37 : (8606:ℝ)/5760 ≤ u := ha37.trans (lt_of_not_ge hnot36).le
    by_cases hnot37 : u ≤ (8607:ℝ)/5760
    · refine ⟨⟨37, by decide⟩, ?_, ?_⟩
      · change (8606:ℝ) ≤ (5760:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (5760:ℝ))).mp hlow37
      · change (5760:ℝ)*u ≤ (8607:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (5760:ℝ))).mp hnot37
    have ha38 : (11476:ℝ)/7680 ≤ (8607:ℝ)/5760 := by norm_num
    have hlow38 : (11476:ℝ)/7680 ≤ u := ha38.trans (lt_of_not_ge hnot37).le
    by_cases hnot38 : u ≤ (11478:ℝ)/7680
    · refine ⟨⟨38, by decide⟩, ?_, ?_⟩
      · change (11476:ℝ) ≤ (7680:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (7680:ℝ))).mp hlow38
      · change (7680:ℝ)*u ≤ (11478:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (7680:ℝ))).mp hnot38
    have ha39 : (7652:ℝ)/5120 ≤ (11478:ℝ)/7680 := by norm_num
    have hlow39 : (7652:ℝ)/5120 ≤ u := ha39.trans (lt_of_not_ge hnot38).le
    by_cases hnot39 : u ≤ (7653:ℝ)/5120
    · refine ⟨⟨39, by decide⟩, ?_, ?_⟩
      · change (7652:ℝ) ≤ (5120:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (5120:ℝ))).mp hlow39
      · change (5120:ℝ)*u ≤ (7653:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (5120:ℝ))).mp hnot39
    have ha40 : (7653:ℝ)/5120 ≤ (7653:ℝ)/5120 := by norm_num
    have hlow40 : (7653:ℝ)/5120 ≤ u := ha40.trans (lt_of_not_ge hnot39).le
    by_cases hnot40 : u ≤ (7654:ℝ)/5120
    · refine ⟨⟨40, by decide⟩, ?_, ?_⟩
      · change (7653:ℝ) ≤ (5120:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (5120:ℝ))).mp hlow40
      · change (5120:ℝ)*u ≤ (7654:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (5120:ℝ))).mp hnot40
    have ha41 : (7654:ℝ)/5120 ≤ (7654:ℝ)/5120 := by norm_num
    have hlow41 : (7654:ℝ)/5120 ≤ u := ha41.trans (lt_of_not_ge hnot40).le
    by_cases hnot41 : u ≤ (7655:ℝ)/5120
    · refine ⟨⟨41, by decide⟩, ?_, ?_⟩
      · change (7654:ℝ) ≤ (5120:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (5120:ℝ))).mp hlow41
      · change (5120:ℝ)*u ≤ (7655:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (5120:ℝ))).mp hnot41
    have ha42 : (5741:ℝ)/3840 ≤ (7655:ℝ)/5120 := by norm_num
    have hlow42 : (5741:ℝ)/3840 ≤ u := ha42.trans (lt_of_not_ge hnot41).le
    by_cases hnot42 : u ≤ (5742:ℝ)/3840
    · refine ⟨⟨42, by decide⟩, ?_, ?_⟩
      · change (5741:ℝ) ≤ (3840:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (3840:ℝ))).mp hlow42
      · change (3840:ℝ)*u ≤ (5742:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (3840:ℝ))).mp hnot42
    have ha43 : (5742:ℝ)/3840 ≤ (5742:ℝ)/3840 := by norm_num
    have hlow43 : (5742:ℝ)/3840 ≤ u := ha43.trans (lt_of_not_ge hnot42).le
    by_cases hnot43 : u ≤ (5743:ℝ)/3840
    · refine ⟨⟨43, by decide⟩, ?_, ?_⟩
      · change (5742:ℝ) ≤ (3840:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (3840:ℝ))).mp hlow43
      · change (3840:ℝ)*u ≤ (5743:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (3840:ℝ))).mp hnot43
    have ha44 : (5743:ℝ)/3840 ≤ (5743:ℝ)/3840 := by norm_num
    have hlow44 : (5743:ℝ)/3840 ≤ u := ha44.trans (lt_of_not_ge hnot43).le
    by_cases hnot44 : u ≤ (5744:ℝ)/3840
    · refine ⟨⟨44, by decide⟩, ?_, ?_⟩
      · change (5743:ℝ) ≤ (3840:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (3840:ℝ))).mp hlow44
      · change (3840:ℝ)*u ≤ (5744:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (3840:ℝ))).mp hnot44
    have ha45 : (11488:ℝ)/7680 ≤ (5744:ℝ)/3840 := by norm_num
    have hlow45 : (11488:ℝ)/7680 ≤ u := ha45.trans (lt_of_not_ge hnot44).le
    by_cases hnot45 : u ≤ (11490:ℝ)/7680
    · refine ⟨⟨45, by decide⟩, ?_, ?_⟩
      · change (11488:ℝ) ≤ (7680:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (7680:ℝ))).mp hlow45
      · change (7680:ℝ)*u ≤ (11490:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (7680:ℝ))).mp hnot45
    have ha46 : (11490:ℝ)/7680 ≤ (11490:ℝ)/7680 := by norm_num
    have hlow46 : (11490:ℝ)/7680 ≤ u := ha46.trans (lt_of_not_ge hnot45).le
    by_cases hnot46 : u ≤ (11491:ℝ)/7680
    · refine ⟨⟨46, by decide⟩, ?_, ?_⟩
      · change (11490:ℝ) ≤ (7680:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (7680:ℝ))).mp hlow46
      · change (7680:ℝ)*u ≤ (11491:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (7680:ℝ))).mp hnot46
    have ha47 : (11491:ℝ)/7680 ≤ (11491:ℝ)/7680 := by norm_num
    have hlow47 : (11491:ℝ)/7680 ≤ u := ha47.trans (lt_of_not_ge hnot46).le
    by_cases hnot47 : u ≤ (11492:ℝ)/7680
    · refine ⟨⟨47, by decide⟩, ?_, ?_⟩
      · change (11491:ℝ) ≤ (7680:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (7680:ℝ))).mp hlow47
      · change (7680:ℝ)*u ≤ (11492:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (7680:ℝ))).mp hnot47
    have ha48 : (12258:ℝ)/8192 ≤ (11492:ℝ)/7680 := by norm_num
    have hlow48 : (12258:ℝ)/8192 ≤ u := ha48.trans (lt_of_not_ge hnot47).le
    by_cases hnot48 : u ≤ (12259:ℝ)/8192
    · refine ⟨⟨48, by decide⟩, ?_, ?_⟩
      · change (12258:ℝ) ≤ (8192:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (8192:ℝ))).mp hlow48
      · change (8192:ℝ)*u ≤ (12259:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (8192:ℝ))).mp hnot48
    have ha49 : (17239:ℝ)/11520 ≤ (12259:ℝ)/8192 := by norm_num
    have hlow49 : (17239:ℝ)/11520 ≤ u := ha49.trans (lt_of_not_ge hnot48).le
    by_cases hnot49 : u ≤ (17240:ℝ)/11520
    · refine ⟨⟨49, by decide⟩, ?_, ?_⟩
      · change (17239:ℝ) ≤ (11520:ℝ)*u
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (11520:ℝ))).mp hlow49
      · change (11520:ℝ)*u ≤ (17240:ℝ)
        simpa only [mul_comm] using (le_div_iff₀ (by norm_num : 0 < (11520:ℝ))).mp hnot49
    exact (hnot49 (hhigh.trans (by norm_num))).elim) he he'
  simpa only [show ((11431:ℝ)/7680)/3 = (11431:ℝ)/23040 by norm_num,
    show ((431:ℝ)/288)/3 = (431:ℝ)/864 by norm_num] using h

end Favard
