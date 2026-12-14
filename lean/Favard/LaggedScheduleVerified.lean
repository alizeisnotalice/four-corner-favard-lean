import Favard.LaggedScheduleData

/-! Kernel decisions for the directed law and moment terms, and all six
complete archived schedules. -/

namespace Favard.LaggedSchedule
open BalancedSchedule

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def LayerValid (l : Layer) : Prop :=
  terminalCheck l = true ∧
  (∀ h : Fin 4,
    capCheck momentLogs opponents[h.val]!.d l.left h.val (policy l h.val false) false = true ∧
    capCheck momentLogs opponents[h.val]!.d l.left h.val (policy l h.val true) true = true) ∧
  ∀ i : Fin 193, stageCheck lawGrid opponents momentLogs l i.val = true

instance (l : Layer) : Decidable (LayerValid l) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem layer0_valid : LayerValid layer0 := by decide +kernel
private theorem layer1_valid : LayerValid layer1 := by decide +kernel
private theorem layer2_valid : LayerValid layer2 := by decide +kernel
private theorem layer3_valid : LayerValid layer3 := by decide +kernel
private theorem layer4_valid : LayerValid layer4 := by decide +kernel
private theorem layer5_valid : LayerValid layer5 := by decide +kernel

theorem layerData_valid (l : Fin 6) : LayerValid (layerData l) := by
  fin_cases l
  · exact layer0_valid
  · exact layer1_valid
  · exact layer2_valid
  · exact layer3_valid
  · exact layer4_valid
  · exact layer5_valid

theorem layers_partition : checkPartition 0 [layer0,layer1,layer2,layer3,layer4,layer5] = true := by
  decide +kernel

theorem lawGrid_valid : ∀ i : Fin 193,
    0 < lawGrid[i.val]!.d ∧ (lawGridBoxes[i.val]!).Valid (i.val:ℤ) lawGrid[i.val]! := by
  decide +kernel

theorem opponents_valid : ∀ h : Fin 4,
    0 < nu h.val ∧ nu h.val < opponents[h.val]!.d ∧
    (opponentsBoxes[h.val]!).Valid (-(magnitude h.val:ℤ)) opponents[h.val]! := by
  decide +kernel

theorem momentLog_witnesses : ∀ (h : Fin 3) (k : Fin 9),
    0 < ((momentMillionths[h.val]!)[k.val]! : ℚ)/1000000 ∧
    ((momentMillionths[h.val]!)[k.val]! : ℚ)/1000000 ≤
      expLower (((momentLogs[h.val]!)[k.val]! : ℚ)/Q) := by
  decide +kernel

theorem momentLog_bound (h : Fin 3) (k : Fin 9) :
    Real.log (((momentMillionths[h.val]!)[k.val]! : ℝ)/1000000) ≤
      ((momentLogs[h.val]!)[k.val]! : ℝ)/Q := by
  obtain ⟨hp,hc⟩ := momentLog_witnesses h k
  simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using
    log_bound_of_expLower hp (show (0:ℚ) ≤ ((momentLogs[h.val]!)[k.val]! : ℚ)/Q by positivity) hc

end Favard.LaggedSchedule
