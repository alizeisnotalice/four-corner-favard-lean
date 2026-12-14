import Favard.BalancedPositiveCertActual144
import Favard.BalancedPositiveCertActual120
import Favard.BalancedPositiveCertActual72
import Favard.BalancedHistoryLogs
import Favard.TiltedPositiveAngularSpatial

/-! The certified witnesses provide the rates used by the arithmetic schedule. -/
noncomputable section
open MeasureTheory Set
namespace Favard.BalancedPositiveCert
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem archivedSpatialMomentTagged17 (i : Fin 3) (j : Fin 9) :
    ∃ C ≥ 0, TiltedPositiveAngular.SpatialMoment (-(BalancedSchedule.magnitude i.val:ℤ))
      (j.val+4) C (((BalancedSchedule.momentMillionths[i.val]!)[j.val]! : ℝ)/1000000) := by
  fin_cases i <;> fin_cases j
  · exact balancedMoment144Order4
  · exact balancedMoment144Order5
  · exact balancedMoment144Order6
  · exact balancedMoment144Order7
  · exact balancedMoment144Order8
  · exact balancedMoment144Order9
  · exact balancedMoment144Order10
  · exact balancedMoment144Order11
  · exact balancedMoment144Order12
  · exact balancedMoment120Order4
  · exact balancedMoment120Order5
  · exact balancedMoment120Order6
  · exact balancedMoment120Order7
  · exact balancedMoment120Order8
  · exact balancedMoment120Order9
  · exact balancedMoment120Order10
  · exact balancedMoment120Order11
  · exact balancedMoment120Order12
  · exact balancedMoment72Order4
  · exact balancedMoment72Order5
  · exact balancedMoment72Order6
  · exact balancedMoment72Order7
  · exact balancedMoment72Order8
  · exact balancedMoment72Order9
  · exact balancedMoment72Order10
  · exact balancedMoment72Order11
  · exact balancedMoment72Order12
end Favard.BalancedPositiveCert

#print axioms Favard.BalancedPositiveCert.archivedSpatialMomentTagged17
