import Favard.BalancedFlatInnerGroup20To28
import Favard.FlatRunMesh16777216From1To4LowerComplete
import Favard.FlatRunMesh16777216From1To4UpperComplete
import Favard.FlatRunMesh8388608From4To8LowerComplete
import Favard.FlatRunMesh8388608From4To8UpperComplete
import Favard.FlatRunMesh4194304From1To2LowerComplete
import Favard.FlatRunMesh4194304From1To2UpperComplete
import Favard.FlatRunMesh4194304From4To8LowerComplete
import Favard.FlatRunMesh4194304From4To8UpperComplete
import Favard.FlatRunMesh4194304From8To16LowerComplete
import Favard.FlatRunMesh4194304From8To16UpperComplete
import Favard.FlatRunMesh2097152From8To16LowerComplete
import Favard.FlatRunMesh2097152From8To16UpperComplete
import Favard.FlatInnerGroup4To5LowerComplete
import Favard.FlatInnerGroup4To5UpperComplete
import Favard.FlatInnerGroup5To6LowerComplete
import Favard.FlatInnerGroup5To6UpperComplete
import Favard.FlatInnerGroup10To11LowerComplete
import Favard.FlatInnerGroup10To11UpperComplete
import Favard.FlatInnerGroup11To12LowerComplete
import Favard.FlatInnerGroup11To12UpperComplete
import Favard.FlatInnerGroup6To8LowerComplete
import Favard.FlatInnerGroup6To8UpperComplete
import Favard.FlatInnerGroup8To10LowerComplete
import Favard.FlatInnerGroup8To10UpperComplete
import Favard.FlatInnerGroup12To16LowerComplete
import Favard.FlatInnerGroup12To16UpperComplete
import Favard.FlatInnerGroup16To20LowerComplete
import Favard.FlatInnerGroup16To20UpperComplete
import Favard.FlatInnerGroup28To32LowerComplete
import Favard.FlatInnerGroup28To32UpperComplete

/-! Discharge all grouped flat rows whose full arithmetic tests have passed. -/
namespace Favard.BalancedRows

open Favard.BalancedSchedule

def flatInnerGroup28To32 : Row := ⟨262144,28,32,330,0,0⟩

def flatInnerGroup16To20 : Row := ⟨262144,16,20,330,0,0⟩
def flatInnerGroup12To16 : Row := ⟨262144,12,16,330,0,0⟩
def flatInnerGroup8To10 : Row := ⟨262144,8,10,330,0,0⟩
def flatInnerGroup6To8 : Row := ⟨262144,6,8,330,0,0⟩
def flatInnerNearZero : Row := ⟨16777216,1,4,330,0,0⟩
def flatInnerFine4To8 : Row := ⟨8388608,4,8,330,0,0⟩
def flatInnerFine1To2 : Row := ⟨4194304,1,2,330,0,0⟩
def flatInnerMesh4194304From4To8 : Row := ⟨4194304,4,8,330,0,0⟩
def flatInnerMesh4194304From8To16 : Row := ⟨4194304,8,16,330,0,0⟩
def flatInnerMesh2097152From8To16 : Row := ⟨2097152,8,16,330,0,0⟩
def flatInnerGroup4To5 : Row := ⟨262144,4,5,330,0,0⟩
def flatInnerGroup5To6 : Row := ⟨262144,5,6,330,0,0⟩
def flatInnerGroup10To11 : Row := ⟨262144,10,11,330,0,0⟩
def flatInnerGroup11To12 : Row := ⟨262144,11,12,330,0,0⟩

theorem flatInnerNearZero_checked : rawFlatRow flatInnerNearZero :=
  ⟨FlatRunMesh16777216From1To4Lower.v,FlatRunMesh16777216From1To4Upper.v,
    FlatRunMesh16777216From1To4Lower.grid_checked,FlatRunMesh16777216From1To4Upper.grid_checked⟩

theorem flatInnerFine4To8_checked : rawFlatRow flatInnerFine4To8 :=
  ⟨FlatRunMesh8388608From4To8Lower.v,FlatRunMesh8388608From4To8Upper.v,
    FlatRunMesh8388608From4To8Lower.grid_checked,FlatRunMesh8388608From4To8Upper.grid_checked⟩

theorem flatInnerFine1To2_checked : rawFlatRow flatInnerFine1To2 :=
  ⟨FlatRunMesh4194304From1To2Lower.v,FlatRunMesh4194304From1To2Upper.v,
    FlatRunMesh4194304From1To2Lower.grid_checked,FlatRunMesh4194304From1To2Upper.grid_checked⟩

theorem flatInnerMesh4194304From4To8_checked : rawFlatRow flatInnerMesh4194304From4To8 :=
  ⟨FlatRunMesh4194304From4To8Lower.v,FlatRunMesh4194304From4To8Upper.v,
    FlatRunMesh4194304From4To8Lower.grid_checked,FlatRunMesh4194304From4To8Upper.grid_checked⟩

theorem flatInnerMesh4194304From8To16_checked : rawFlatRow flatInnerMesh4194304From8To16 :=
  ⟨FlatRunMesh4194304From8To16Lower.v,FlatRunMesh4194304From8To16Upper.v,
    FlatRunMesh4194304From8To16Lower.grid_checked,FlatRunMesh4194304From8To16Upper.grid_checked⟩

theorem flatInnerMesh2097152From8To16_checked : rawFlatRow flatInnerMesh2097152From8To16 :=
  ⟨FlatRunMesh2097152From8To16Lower.v,FlatRunMesh2097152From8To16Upper.v,
    FlatRunMesh2097152From8To16Lower.grid_checked,FlatRunMesh2097152From8To16Upper.grid_checked⟩

theorem flatInnerGroup4To5_checked : rawFlatRow flatInnerGroup4To5 :=
  ⟨FlatInnerGroup4To5Lower.v,FlatInnerGroup4To5Upper.v,
    FlatInnerGroup4To5Lower.grid_checked,FlatInnerGroup4To5Upper.grid_checked⟩

theorem flatInnerGroup5To6_checked : rawFlatRow flatInnerGroup5To6 :=
  ⟨FlatInnerGroup5To6Lower.v,FlatInnerGroup5To6Upper.v,
    FlatInnerGroup5To6Lower.grid_checked,FlatInnerGroup5To6Upper.grid_checked⟩

theorem flatInnerGroup10To11_checked : rawFlatRow flatInnerGroup10To11 :=
  ⟨FlatInnerGroup10To11Lower.v,FlatInnerGroup10To11Upper.v,
    FlatInnerGroup10To11Lower.grid_checked,FlatInnerGroup10To11Upper.grid_checked⟩

theorem flatInnerGroup11To12_checked : rawFlatRow flatInnerGroup11To12 :=
  ⟨FlatInnerGroup11To12Lower.v,FlatInnerGroup11To12Upper.v,
    FlatInnerGroup11To12Lower.grid_checked,FlatInnerGroup11To12Upper.grid_checked⟩

theorem flatInnerGroup6To8_checked : rawFlatRow flatInnerGroup6To8 :=
  ⟨FlatInnerGroup6To8Lower.v,FlatInnerGroup6To8Upper.v,
    FlatInnerGroup6To8Lower.grid_checked,FlatInnerGroup6To8Upper.grid_checked⟩

theorem flatInnerGroup8To10_checked : rawFlatRow flatInnerGroup8To10 :=
  ⟨FlatInnerGroup8To10Lower.v,FlatInnerGroup8To10Upper.v,
    FlatInnerGroup8To10Lower.grid_checked,FlatInnerGroup8To10Upper.grid_checked⟩

theorem flatInnerGroup12To16_checked : rawFlatRow flatInnerGroup12To16 :=
  ⟨FlatInnerGroup12To16Lower.v,FlatInnerGroup12To16Upper.v,
    FlatInnerGroup12To16Lower.grid_checked,FlatInnerGroup12To16Upper.grid_checked⟩

theorem flatInnerGroup16To20_checked : rawFlatRow flatInnerGroup16To20 :=
  ⟨FlatInnerGroup16To20Lower.v,FlatInnerGroup16To20Upper.v,
    FlatInnerGroup16To20Lower.grid_checked,FlatInnerGroup16To20Upper.grid_checked⟩

theorem flatInnerGroup28To32_checked : rawFlatRow flatInnerGroup28To32 :=
  ⟨FlatInnerGroup28To32Lower.v,FlatInnerGroup28To32Upper.v,
    FlatInnerGroup28To32Lower.grid_checked,FlatInnerGroup28To32Upper.grid_checked⟩

def verifiedInnerGroupedRows : List Row :=
  [flatInnerNearZero,flatInnerFine1To2,flatInnerFine4To8,flatInnerMesh4194304From4To8,
    flatInnerMesh4194304From8To16,flatInnerMesh2097152From8To16,flatInnerGroup4To5,flatInnerGroup5To6,flatInnerGroup6To8,
    flatInnerGroup8To10,flatInnerGroup10To11,flatInnerGroup11To12,flatInnerGroup12To16,flatInnerGroup16To20,
    flatInnerGroup20To28,flatInnerGroup28To32]

def InnerFlatUncheckedGroupsAfterReplay : Prop :=
  ∀ r ∈ innerGroupedRows, r ∉ verifiedInnerGroupedRows → rawFlatRow r

theorem uncheckedInnerGroups_count :
    (innerGroupedRows.filter (fun r => decide (r ∉ verifiedInnerGroupedRows))).length = 0 := by
  decide +kernel

theorem rawFlatRow_of_verified_group {r : Row} (h : r ∈ verifiedInnerGroupedRows) : rawFlatRow r := by
  simp only [verifiedInnerGroupedRows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact flatInnerNearZero_checked
  · exact flatInnerFine1To2_checked
  · exact flatInnerFine4To8_checked
  · exact flatInnerMesh4194304From4To8_checked
  · exact flatInnerMesh4194304From8To16_checked
  · exact flatInnerMesh2097152From8To16_checked
  · exact flatInnerGroup4To5_checked
  · exact flatInnerGroup5To6_checked
  · exact flatInnerGroup6To8_checked
  · exact flatInnerGroup8To10_checked
  · exact flatInnerGroup10To11_checked
  · exact flatInnerGroup11To12_checked
  · exact flatInnerGroup12To16_checked
  · exact flatInnerGroup16To20_checked
  · exact flatInnerGroup20To28_checked
  · exact flatInnerGroup28To32_checked

theorem endpointFlatInput_zone1_after_group_replay
    (hGroups : InnerFlatUncheckedGroupsAfterReplay) (hRows : InnerFlatUngrouped) :
    EndpointFlatInput (12287/12289) 1 zone1 := by
  apply endpointFlatInput_zone1_of_groups _ hRows
  intro r hr
  by_cases h : r ∈ verifiedInnerGroupedRows
  · exact rawFlatRow_of_verified_group h
  · exact hGroups r hr h

end Favard.BalancedRows
