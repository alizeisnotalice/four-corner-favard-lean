import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window147968 : fastPackedCompare row word 147968 512 false = true ∧ fastPackedPositive row word 147968 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window148480 : fastPackedCompare row word 148480 512 false = true ∧ fastPackedPositive row word 148480 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window148992 : fastPackedCompare row word 148992 512 false = true ∧ fastPackedPositive row word 148992 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window149504 : fastPackedCompare row word 149504 512 false = true ∧ fastPackedPositive row word 149504 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
