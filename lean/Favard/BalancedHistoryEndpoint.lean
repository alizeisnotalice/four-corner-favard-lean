import Favard.BalancedHistoryEndpointCore
import Favard.BalancedHistoryLogs

/-! The archived zone data satisfy the endpoint's checked-cost hypothesis. -/
namespace Favard.BalancedSchedule

private theorem checked_cons {z : Zone} {l : Layer} {ls : List Layer}
    (hl : checkLayer laws opponents momentLogs z l = true)
    (hs : ∀ m ∈ ls, checkLayer laws opponents momentLogs z m = true) :
    ∀ m ∈ l::ls, checkLayer laws opponents momentLogs z m = true := by
  intro m hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hl
  · exact hs m hm

set_option maxRecDepth 2500 in
theorem zone1_checked (l : Layer) (hl : l ∈ zone1Layers) :
    checkLayer laws opponents momentLogs zone1 l = true := by
  have ht : ∀ m ∈ zone1Layers, checkLayer laws opponents momentLogs zone1 m = true :=
    checked_cons zone1Layer0_checked (
      checked_cons zone1Layer1_checked (
      checked_cons zone1Layer2_checked (
      checked_cons zone1Layer3_checked (
      checked_cons zone1Layer4_checked (
      checked_cons zone1Layer5_checked (
      checked_cons zone1Layer6_checked (
      checked_cons zone1Layer7_checked (
      checked_cons zone1Layer8_checked (
      checked_cons zone1Layer9_checked (
      checked_cons zone1Layer10_checked (
      checked_cons zone1Layer11_checked (
      checked_cons zone1Layer12_checked (
      checked_cons zone1Layer13_checked (
      checked_cons zone1Layer14_checked (
      checked_cons zone1Layer15_checked (
      checked_cons zone1Layer16_checked (
      checked_cons zone1Layer17_checked (
      checked_cons zone1Layer18_checked (
      checked_cons zone1Layer19_checked (
      checked_cons zone1Layer20_checked (
      checked_cons zone1Layer21_checked (
      checked_cons zone1Layer22_checked (
      checked_cons zone1Layer23_checked (
      checked_cons zone1Layer24_checked (
      checked_cons zone1Layer25_checked (
      checked_cons zone1Layer26_checked (
      checked_cons zone1Layer27_checked (
      checked_cons zone1Layer28_checked (
      checked_cons zone1Layer29_checked (
      checked_cons zone1Layer30_checked (
      checked_cons zone1Layer31_checked (
      checked_cons zone1Layer32_checked (
      checked_cons zone1Layer33_checked (
      (by simp)))))))))))))))))))))))))))))))))))
  exact ht l hl

theorem zone1_finalCost (i : Fin zone1Layers.length) : finalCostChecked zone1 zone1Layers[i] :=
  finalCost_of_checkLayer (zone1_checked _ (List.getElem_mem i.isLt))

set_option maxRecDepth 2500 in
theorem zone2_checked (l : Layer) (hl : l ∈ zone2Layers) :
    checkLayer laws opponents momentLogs zone2 l = true := by
  have ht : ∀ m ∈ zone2Layers, checkLayer laws opponents momentLogs zone2 m = true :=
    checked_cons zone2Layer0_checked (
      checked_cons zone2Layer1_checked (
      checked_cons zone2Layer2_checked (
      checked_cons zone2Layer3_checked (
      (by simp)))))
  exact ht l hl

theorem zone2_finalCost (i : Fin zone2Layers.length) : finalCostChecked zone2 zone2Layers[i] :=
  finalCost_of_checkLayer (zone2_checked _ (List.getElem_mem i.isLt))

end Favard.BalancedSchedule
