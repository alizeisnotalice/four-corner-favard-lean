import Favard.LaggedScheduleSound
import Favard.LaggedHistory

/-! The complete archived stages use the same layers and terminal expenses
as the first-gap tail integration. -/

namespace Favard.LaggedSchedule

theorem layerData_matches_history (p : Fin 6) :
    (layerData p).left = laggedHistoryLeft p ∧ (layerData p).right = laggedHistoryRight p ∧
    (stageData p 192).long = laggedHistoryLong p := by
  fin_cases p <;> decide +kernel

theorem layerData_terminal_cost (p : Fin 6) :
    long p 192+(((layerData p).right:ℝ)/1000000+laggedHistoryBeta*Real.log laggedHistoryRho)/5 ≤
      (999000956:ℝ)/1000000000 := by
  rw [long,(layerData_matches_history p).2.1,(layerData_matches_history p).2.2]
  exact laggedHistory_terminal_cost p

end Favard.LaggedSchedule
