import Favard.BalancedFlatOuterWide
import Favard.FlatOuterWideLowerComplete
import Favard.FlatOuterWideUpperComplete

/-! Full outer flat input from two spatial profiles on its entire parameter range. -/
namespace Favard.BalancedRows

open Favard.BalancedSchedule

theorem flatOuterWide_checked : rawFlatRow flatOuterWideRow :=
  ⟨FlatOuterWideLower.v,FlatOuterWideUpper.v,
    FlatOuterWideLower.grid_checked,FlatOuterWideUpper.grid_checked⟩

theorem endpointFlatInput_zone2_wide :
    EndpointFlatInput (138221/138259) (12287/12289) zone2 :=
  endpointFlatInput_zone2_of_wide_arithmetic flatOuterWide_checked

end Favard.BalancedRows
