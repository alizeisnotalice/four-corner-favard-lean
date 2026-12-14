import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window520 : fastPackedCompare row word 520 512 false = true ∧ fastPackedPositive row word 520 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window1032 : fastPackedCompare row word 1032 512 false = true ∧ fastPackedPositive row word 1032 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window1544 : fastPackedCompare row word 1544 512 false = true ∧ fastPackedPositive row word 1544 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window2056 : fastPackedCompare row word 2056 512 false = true ∧ fastPackedPositive row word 2056 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
