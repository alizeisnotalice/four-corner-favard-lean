import Favard.BalancedFlatInnerGroups
import Favard.FlatInnerGroup20To28LowerComplete
import Favard.FlatInnerGroup20To28UpperComplete

/-! The verified inner witness shared by the eight archived rows from 20 through 27. -/
namespace Favard.BalancedRows

open Favard.BalancedSchedule

def flatInnerGroup20To28 : Row := ⟨262144,20,28,330,0,0⟩

theorem flatInnerGroup20To28_checked : rawFlatRow flatInnerGroup20To28 :=
  ⟨FlatInnerGroup20To28Lower.v,FlatInnerGroup20To28Upper.v,
    FlatInnerGroup20To28Lower.grid_checked,FlatInnerGroup20To28Upper.grid_checked⟩

def InnerFlatUncheckedGroups : Prop :=
  ∀ r ∈ innerGroupedRows, r ≠ flatInnerGroup20To28 → rawFlatRow r

theorem endpointFlatInput_zone1_after_checked_group
    (hGroups : InnerFlatUncheckedGroups) (hRows : InnerFlatUngrouped) :
    EndpointFlatInput (12287/12289) 1 zone1 := by
  apply endpointFlatInput_zone1_of_groups _ hRows
  intro r hr
  by_cases hg : r = flatInnerGroup20To28
  · subst r
    exact flatInnerGroup20To28_checked
  · exact hGroups r hr hg

end Favard.BalancedRows
