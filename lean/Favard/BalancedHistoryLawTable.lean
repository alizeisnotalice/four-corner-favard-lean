import Favard.BalancedHistoryLawData
import Favard.BalancedHistoryLawBridge

/-! Uniform statements over the archived grid and opposing digit laws. -/
noncomputable section
namespace Favard.BalancedSchedule

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def LawEncloses (law : Law) (h : ℤ) : Prop :=
  (psiLower law:ℝ) ≤ tiltPsi h ∧ tiltPsi h ≤ (psiUpper law:ℝ) ∧
  (dLower law:ℝ) ≤ tiltDecay h

theorem gridEnclosures (i : Fin 193) : LawEncloses laws[i.val]! (i.val:ℤ) := by
  fin_cases i
  · exact LawBox.sound_actual gridBox0_valid
  · exact LawBox.sound_actual gridBox1_valid
  · exact LawBox.sound_actual gridBox2_valid
  · exact LawBox.sound_actual gridBox3_valid
  · exact LawBox.sound_actual gridBox4_valid
  · exact LawBox.sound_actual gridBox5_valid
  · exact LawBox.sound_actual gridBox6_valid
  · exact LawBox.sound_actual gridBox7_valid
  · exact LawBox.sound_actual gridBox8_valid
  · exact LawBox.sound_actual gridBox9_valid
  · exact LawBox.sound_actual gridBox10_valid
  · exact LawBox.sound_actual gridBox11_valid
  · exact LawBox.sound_actual gridBox12_valid
  · exact LawBox.sound_actual gridBox13_valid
  · exact LawBox.sound_actual gridBox14_valid
  · exact LawBox.sound_actual gridBox15_valid
  · exact LawBox.sound_actual gridBox16_valid
  · exact LawBox.sound_actual gridBox17_valid
  · exact LawBox.sound_actual gridBox18_valid
  · exact LawBox.sound_actual gridBox19_valid
  · exact LawBox.sound_actual gridBox20_valid
  · exact LawBox.sound_actual gridBox21_valid
  · exact LawBox.sound_actual gridBox22_valid
  · exact LawBox.sound_actual gridBox23_valid
  · exact LawBox.sound_actual gridBox24_valid
  · exact LawBox.sound_actual gridBox25_valid
  · exact LawBox.sound_actual gridBox26_valid
  · exact LawBox.sound_actual gridBox27_valid
  · exact LawBox.sound_actual gridBox28_valid
  · exact LawBox.sound_actual gridBox29_valid
  · exact LawBox.sound_actual gridBox30_valid
  · exact LawBox.sound_actual gridBox31_valid
  · exact LawBox.sound_actual gridBox32_valid
  · exact LawBox.sound_actual gridBox33_valid
  · exact LawBox.sound_actual gridBox34_valid
  · exact LawBox.sound_actual gridBox35_valid
  · exact LawBox.sound_actual gridBox36_valid
  · exact LawBox.sound_actual gridBox37_valid
  · exact LawBox.sound_actual gridBox38_valid
  · exact LawBox.sound_actual gridBox39_valid
  · exact LawBox.sound_actual gridBox40_valid
  · exact LawBox.sound_actual gridBox41_valid
  · exact LawBox.sound_actual gridBox42_valid
  · exact LawBox.sound_actual gridBox43_valid
  · exact LawBox.sound_actual gridBox44_valid
  · exact LawBox.sound_actual gridBox45_valid
  · exact LawBox.sound_actual gridBox46_valid
  · exact LawBox.sound_actual gridBox47_valid
  · exact LawBox.sound_actual gridBox48_valid
  · exact LawBox.sound_actual gridBox49_valid
  · exact LawBox.sound_actual gridBox50_valid
  · exact LawBox.sound_actual gridBox51_valid
  · exact LawBox.sound_actual gridBox52_valid
  · exact LawBox.sound_actual gridBox53_valid
  · exact LawBox.sound_actual gridBox54_valid
  · exact LawBox.sound_actual gridBox55_valid
  · exact LawBox.sound_actual gridBox56_valid
  · exact LawBox.sound_actual gridBox57_valid
  · exact LawBox.sound_actual gridBox58_valid
  · exact LawBox.sound_actual gridBox59_valid
  · exact LawBox.sound_actual gridBox60_valid
  · exact LawBox.sound_actual gridBox61_valid
  · exact LawBox.sound_actual gridBox62_valid
  · exact LawBox.sound_actual gridBox63_valid
  · exact LawBox.sound_actual gridBox64_valid
  · exact LawBox.sound_actual gridBox65_valid
  · exact LawBox.sound_actual gridBox66_valid
  · exact LawBox.sound_actual gridBox67_valid
  · exact LawBox.sound_actual gridBox68_valid
  · exact LawBox.sound_actual gridBox69_valid
  · exact LawBox.sound_actual gridBox70_valid
  · exact LawBox.sound_actual gridBox71_valid
  · exact LawBox.sound_actual gridBox72_valid
  · exact LawBox.sound_actual gridBox73_valid
  · exact LawBox.sound_actual gridBox74_valid
  · exact LawBox.sound_actual gridBox75_valid
  · exact LawBox.sound_actual gridBox76_valid
  · exact LawBox.sound_actual gridBox77_valid
  · exact LawBox.sound_actual gridBox78_valid
  · exact LawBox.sound_actual gridBox79_valid
  · exact LawBox.sound_actual gridBox80_valid
  · exact LawBox.sound_actual gridBox81_valid
  · exact LawBox.sound_actual gridBox82_valid
  · exact LawBox.sound_actual gridBox83_valid
  · exact LawBox.sound_actual gridBox84_valid
  · exact LawBox.sound_actual gridBox85_valid
  · exact LawBox.sound_actual gridBox86_valid
  · exact LawBox.sound_actual gridBox87_valid
  · exact LawBox.sound_actual gridBox88_valid
  · exact LawBox.sound_actual gridBox89_valid
  · exact LawBox.sound_actual gridBox90_valid
  · exact LawBox.sound_actual gridBox91_valid
  · exact LawBox.sound_actual gridBox92_valid
  · exact LawBox.sound_actual gridBox93_valid
  · exact LawBox.sound_actual gridBox94_valid
  · exact LawBox.sound_actual gridBox95_valid
  · exact LawBox.sound_actual gridBox96_valid
  · exact LawBox.sound_actual gridBox97_valid
  · exact LawBox.sound_actual gridBox98_valid
  · exact LawBox.sound_actual gridBox99_valid
  · exact LawBox.sound_actual gridBox100_valid
  · exact LawBox.sound_actual gridBox101_valid
  · exact LawBox.sound_actual gridBox102_valid
  · exact LawBox.sound_actual gridBox103_valid
  · exact LawBox.sound_actual gridBox104_valid
  · exact LawBox.sound_actual gridBox105_valid
  · exact LawBox.sound_actual gridBox106_valid
  · exact LawBox.sound_actual gridBox107_valid
  · exact LawBox.sound_actual gridBox108_valid
  · exact LawBox.sound_actual gridBox109_valid
  · exact LawBox.sound_actual gridBox110_valid
  · exact LawBox.sound_actual gridBox111_valid
  · exact LawBox.sound_actual gridBox112_valid
  · exact LawBox.sound_actual gridBox113_valid
  · exact LawBox.sound_actual gridBox114_valid
  · exact LawBox.sound_actual gridBox115_valid
  · exact LawBox.sound_actual gridBox116_valid
  · exact LawBox.sound_actual gridBox117_valid
  · exact LawBox.sound_actual gridBox118_valid
  · exact LawBox.sound_actual gridBox119_valid
  · exact LawBox.sound_actual gridBox120_valid
  · exact LawBox.sound_actual gridBox121_valid
  · exact LawBox.sound_actual gridBox122_valid
  · exact LawBox.sound_actual gridBox123_valid
  · exact LawBox.sound_actual gridBox124_valid
  · exact LawBox.sound_actual gridBox125_valid
  · exact LawBox.sound_actual gridBox126_valid
  · exact LawBox.sound_actual gridBox127_valid
  · exact LawBox.sound_actual gridBox128_valid
  · exact LawBox.sound_actual gridBox129_valid
  · exact LawBox.sound_actual gridBox130_valid
  · exact LawBox.sound_actual gridBox131_valid
  · exact LawBox.sound_actual gridBox132_valid
  · exact LawBox.sound_actual gridBox133_valid
  · exact LawBox.sound_actual gridBox134_valid
  · exact LawBox.sound_actual gridBox135_valid
  · exact LawBox.sound_actual gridBox136_valid
  · exact LawBox.sound_actual gridBox137_valid
  · exact LawBox.sound_actual gridBox138_valid
  · exact LawBox.sound_actual gridBox139_valid
  · exact LawBox.sound_actual gridBox140_valid
  · exact LawBox.sound_actual gridBox141_valid
  · exact LawBox.sound_actual gridBox142_valid
  · exact LawBox.sound_actual gridBox143_valid
  · exact LawBox.sound_actual gridBox144_valid
  · exact LawBox.sound_actual gridBox145_valid
  · exact LawBox.sound_actual gridBox146_valid
  · exact LawBox.sound_actual gridBox147_valid
  · exact LawBox.sound_actual gridBox148_valid
  · exact LawBox.sound_actual gridBox149_valid
  · exact LawBox.sound_actual gridBox150_valid
  · exact LawBox.sound_actual gridBox151_valid
  · exact LawBox.sound_actual gridBox152_valid
  · exact LawBox.sound_actual gridBox153_valid
  · exact LawBox.sound_actual gridBox154_valid
  · exact LawBox.sound_actual gridBox155_valid
  · exact LawBox.sound_actual gridBox156_valid
  · exact LawBox.sound_actual gridBox157_valid
  · exact LawBox.sound_actual gridBox158_valid
  · exact LawBox.sound_actual gridBox159_valid
  · exact LawBox.sound_actual gridBox160_valid
  · exact LawBox.sound_actual gridBox161_valid
  · exact LawBox.sound_actual gridBox162_valid
  · exact LawBox.sound_actual gridBox163_valid
  · exact LawBox.sound_actual gridBox164_valid
  · exact LawBox.sound_actual gridBox165_valid
  · exact LawBox.sound_actual gridBox166_valid
  · exact LawBox.sound_actual gridBox167_valid
  · exact LawBox.sound_actual gridBox168_valid
  · exact LawBox.sound_actual gridBox169_valid
  · exact LawBox.sound_actual gridBox170_valid
  · exact LawBox.sound_actual gridBox171_valid
  · exact LawBox.sound_actual gridBox172_valid
  · exact LawBox.sound_actual gridBox173_valid
  · exact LawBox.sound_actual gridBox174_valid
  · exact LawBox.sound_actual gridBox175_valid
  · exact LawBox.sound_actual gridBox176_valid
  · exact LawBox.sound_actual gridBox177_valid
  · exact LawBox.sound_actual gridBox178_valid
  · exact LawBox.sound_actual gridBox179_valid
  · exact LawBox.sound_actual gridBox180_valid
  · exact LawBox.sound_actual gridBox181_valid
  · exact LawBox.sound_actual gridBox182_valid
  · exact LawBox.sound_actual gridBox183_valid
  · exact LawBox.sound_actual gridBox184_valid
  · exact LawBox.sound_actual gridBox185_valid
  · exact LawBox.sound_actual gridBox186_valid
  · exact LawBox.sound_actual gridBox187_valid
  · exact LawBox.sound_actual gridBox188_valid
  · exact LawBox.sound_actual gridBox189_valid
  · exact LawBox.sound_actual gridBox190_valid
  · exact LawBox.sound_actual gridBox191_valid
  · exact LawBox.sound_actual gridBox192_valid


theorem opponentEnclosures (i : Fin 4) :
    LawEncloses opponents[i.val]! (-(magnitude i.val:ℤ)) := by
  fin_cases i
  · exact LawBox.sound_actual oppBox0_valid
  · exact LawBox.sound_actual oppBox1_valid
  · exact LawBox.sound_actual oppBox2_valid
  · exact LawBox.sound_actual oppBox3_valid


private theorem grid_positive_nat : ∀ i : Fin 193, 0 < laws[i.val]!.d := by
  decide +kernel

theorem grid_positive_decay (i : Fin 193) :
    0 < (dLower laws[i.val]!:ℝ) ∧ (dLower laws[i.val]!:ℝ) ≤ tiltDecay (i.val:ℤ) := by
  refine ⟨?_,(gridEnclosures i).2.2⟩
  have hp : (0:ℝ) < (laws[i.val]!.d:Nat) := by exact_mod_cast grid_positive_nat i
  simp only [dLower,Rat.cast_div,Rat.cast_natCast]
  exact div_pos hp (by norm_num [Q])

private theorem opp1_pos_nat : ∀ i : Fin 4,
    0 < upperNu zone1 i.val ∧ upperNu zone1 i.val < opponents[i.val]!.d := by
  decide +kernel

private theorem opp2_pos_nat : ∀ i : Fin 4,
    0 < upperNu zone2 i.val ∧ upperNu zone2 i.val < opponents[i.val]!.d := by
  decide +kernel

theorem opponent_positive_decay {z : Zone} (hz : z=zone1 ∨ z=zone2) (i : Fin 4) :
    0 < (upperNu z i.val:ℝ)/Q ∧ (upperNu z i.val:ℝ)/Q < (dLower opponents[i.val]!:ℝ)
      ∧ (dLower opponents[i.val]!:ℝ) ≤ tiltDecay (-(magnitude i.val:ℤ)) := by
  have hn : 0 < upperNu z i.val ∧ upperNu z i.val < opponents[i.val]!.d := by
    rcases hz with rfl | rfl
    · exact opp1_pos_nat i
    · exact opp2_pos_nat i
  simp only [dLower,Rat.cast_div,Rat.cast_natCast]
  refine ⟨div_pos (by exact_mod_cast hn.1) (by norm_num [Q]),?_,?_⟩
  · exact div_lt_div_of_pos_right (by exact_mod_cast hn.2) (by norm_num [Q])
  · simpa only [dLower,Rat.cast_div,Rat.cast_natCast] using (opponentEnclosures i).2.2

end Favard.BalancedSchedule
