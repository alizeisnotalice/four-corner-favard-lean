import Favard.BalancedFlatInnerCheckedGroups

/-! A variable-mesh cover of the inner balanced endpoint interval. -/
namespace Favard.BalancedRows

open Favard.BalancedSchedule

def flatInnerMesh2097152From16To32 : Row := ⟨2097152,16,32,330,0,0⟩

def innerReducedRows : List Row := [
  flatInnerNearZero, flatInnerFine1To2,
  flatInnerFine4To8,
  flatInnerMesh4194304From4To8, flatInnerMesh4194304From8To16,
  flatInnerMesh2097152From8To16, flatInnerMesh2097152From16To32,
  flatInnerGroup4To5, flatInnerGroup5To6,
  flatInnerGroup6To8, flatInnerGroup8To10,
  flatInnerGroup10To11, flatInnerGroup11To12,
  flatInnerGroup12To16, flatInnerGroup16To20,
  flatInnerGroup20To28, flatInnerGroup28To32]

def InnerFlatReducedRemaining : Prop :=
  ∀ r ∈ innerReducedRows, r ∉ verifiedInnerGroupedRows → rawFlatRow r

theorem innerReducedChain : chain 330 (1/16777216) (1/8192) innerReducedRows :=
  chain_of_metadata 330 1 16777216 1 8192 innerReducedRows (by decide) (by decide)
    (by decide +kernel)

theorem innerReducedRemaining_eq :
    innerReducedRows.filter (fun r => decide (r ∉ verifiedInnerGroupedRows)) =
      [flatInnerMesh2097152From16To32] := by
  decide +kernel

theorem innerFlatReducedRemaining_of_last (h : rawFlatRow flatInnerMesh2097152From16To32) :
    InnerFlatReducedRemaining := by
  intro r hr hu
  have hm : r ∈ [flatInnerMesh2097152From16To32] := by
    rw [← innerReducedRemaining_eq]
    exact List.mem_filter.mpr ⟨hr, decide_eq_true hu⟩
  rwa [List.mem_singleton.mp hm]

theorem endpointFlatInput_zone1_of_reduced_cover (h : InnerFlatReducedRemaining) :
    EndpointFlatInput (12287/12289) 1 zone1 := by
  apply endpointFlatInput_zone1_of_chain (by decide +kernel) innerReducedChain
  intro r hr
  by_cases hh : r ∈ verifiedInnerGroupedRows
  · exact rawFlatRow_of_verified_group hh
  · exact h r hr hh

end Favard.BalancedRows
