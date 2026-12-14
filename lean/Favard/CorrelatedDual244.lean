import Favard.CorrelatedDualPacketReplay
import Favard.CorrelatedDual244Assembly

/-! Width-four shared inverse-square witness around archived row 244. -/
noncomputable section
open Set

namespace Favard.DualCorrelated

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

macro "replayCorrelatedPackets" : tactic =>
  `(tactic| repeat' first | exact True.intro | refine ⟨?_, by decide +kernel⟩)

theorem row244Panel0_checked : Checked row244Panel0 180 115313 100000 := by
  refine checked_of_packets row244Panel0 180
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · replayCorrelatedPackets
  · replayCorrelatedPackets

#print axioms row244Panel0_checked

theorem row244Panel1_checked : Checked row244Panel1 180 115313 100000 := by
  refine checked_of_packets row244Panel1 180
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · replayCorrelatedPackets
  · replayCorrelatedPackets

#print axioms row244Panel1_checked

theorem row244Panel2_checked : Checked row244Panel2 180 115313 100000 := by
  refine checked_of_packets row244Panel2 180
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · replayCorrelatedPackets
  · replayCorrelatedPackets

#print axioms row244Panel2_checked

theorem row244Panel3_checked : Checked row244Panel3 180 115313 100000 := by
  refine checked_of_packets row244Panel3 180
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · replayCorrelatedPackets
  · replayCorrelatedPackets

#print axioms row244Panel3_checked

/-- The four closed panels share the same coarse profile and spatial weight. -/
theorem row244_widthFour {u : ℝ} (hu : u ∈ Icc (1933/1440:ℝ) (1937/1440)) :
    DualSpatial.Row 2 u (115313/100000) (DualRows.weight row244Panel0)
      (coarseProfile row244Panel0 180) :=
  row244_widthFour_of_checked row244Panel0_checked row244Panel1_checked
    row244Panel2_checked row244Panel3_checked hu

#print axioms row244_widthFour

end Favard.DualCorrelated
