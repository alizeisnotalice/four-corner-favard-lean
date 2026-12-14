import Favard.BalancedHistory
import Favard.BalancedHistoryStageSound

/-! The archived final row supplies the exact threshold product. -/
noncomputable section
namespace Favard.BalancedSchedule

def lastLong (l : Layer) : Nat := (l.stages.getLast?.map Stage.long).getD 0
def finalCostChecked (z : Zone) (l : Layer) : Prop :=
  1000*(5*(lastLong l*billionth)+l.right*millionth)+1033*z.logRho ≤
    5000*(999000993*billionth)

theorem finalCost_of_checkLayer {z : Zone} {l : Layer}
    {ls : List Law} {op : Array Law} {logs : Array (Array Nat)}
    (h : checkLayer ls op logs z l = true) : finalCostChecked z l := by
  obtain ⟨caps,hc⟩ := checkLayer_exists_stages h
  have he := terminal_of_checkStages hc
  have hl : ((l.stages.getLast?.map
      (fun st => st.long*billionth)).getD 0) = lastLong l*billionth := by
    unfold lastLong
    cases l.stages.getLast? <;> simp
  rw [hl] at he
  simp only [endpointTest,Bool.and_eq_true,decide_eq_true_eq] at he
  unfold finalCostChecked
  have hR := Nat.mul_le_mul_left 5000 (Nat.mul_le_mul_right billionth he.1.2)
  exact he.2.le.trans hR

theorem finalCost_sound {z : Zone} {l : Layer} (h : finalCostChecked z l) {rho : ℝ}
    (hlog : Real.log rho ≤ (z.logRho:ℝ)/Q) :
    lastLong l / (1000000000:ℝ) + (l.right/(1000000:ℝ)+(1033/1000:ℝ)*Real.log rho)/5
      ≤ balancedHistoryM := by
  simp only [finalCostChecked,billionth,millionth] at h
  have h' : 1000*(5*((lastLong l:ℝ)*100000)+(l.right:ℝ)*100000000)+1033*(z.logRho:ℝ) ≤
      5000*(999000993*100000:ℝ) := by exact_mod_cast h
  norm_num [Q] at hlog
  unfold balancedHistoryM
  linarith

end Favard.BalancedSchedule
