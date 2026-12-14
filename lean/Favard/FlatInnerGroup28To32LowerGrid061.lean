import Favard.FlatInnerGroup28To32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Lower
open FlatLanes

theorem window117256 : fastPackedCompare row word 117256 512 false = true ∧ fastPackedPositive row word 117256 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window117768 : fastPackedCompare row word 117768 512 false = true ∧ fastPackedPositive row word 117768 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window118280 : fastPackedCompare row word 118280 512 false = true ∧ fastPackedPositive row word 118280 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window118792 : fastPackedCompare row word 118792 512 false = true ∧ fastPackedPositive row word 118792 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Lower
