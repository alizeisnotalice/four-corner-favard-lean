import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window52228 : fastPackedCompare row word 52228 512 false = true ∧ fastPackedPositive row word 52228 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window52740 : fastPackedCompare row word 52740 512 false = true ∧ fastPackedPositive row word 52740 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window53252 : fastPackedCompare row word 53252 512 false = true ∧ fastPackedPositive row word 53252 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window53764 : fastPackedCompare row word 53764 512 false = true ∧ fastPackedPositive row word 53764 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
