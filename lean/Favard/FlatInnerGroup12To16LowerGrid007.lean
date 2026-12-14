import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window12808 : fastPackedCompare row word 12808 512 false = true ∧ fastPackedPositive row word 12808 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window13320 : fastPackedCompare row word 13320 512 false = true ∧ fastPackedPositive row word 13320 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window13832 : fastPackedCompare row word 13832 512 false = true ∧ fastPackedPositive row word 13832 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window14344 : fastPackedCompare row word 14344 512 false = true ∧ fastPackedPositive row word 14344 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
