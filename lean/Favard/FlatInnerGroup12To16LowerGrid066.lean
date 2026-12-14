import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window127492 : fastPackedCompare row word 127492 512 false = true ∧ fastPackedPositive row word 127492 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window128004 : fastPackedCompare row word 128004 512 false = true ∧ fastPackedPositive row word 128004 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window128516 : fastPackedCompare row word 128516 512 false = true ∧ fastPackedPositive row word 128516 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window129028 : fastPackedCompare row word 129028 512 false = true ∧ fastPackedPositive row word 129028 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
