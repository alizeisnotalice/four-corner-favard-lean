import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window185348 : fastPackedCompare row word 185348 512 false = true ∧ fastPackedPositive row word 185348 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window185860 : fastPackedCompare row word 185860 512 false = true ∧ fastPackedPositive row word 185860 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window186372 : fastPackedCompare row word 186372 512 false = true ∧ fastPackedPositive row word 186372 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window186884 : fastPackedCompare row word 186884 512 false = true ∧ fastPackedPositive row word 186884 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
