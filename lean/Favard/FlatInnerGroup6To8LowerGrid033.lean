import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window65026 : fastPackedCompare row word 65026 506 false = true ∧ fastPackedPositive row word 65026 506 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65532 : fastPackedCompare row word 65532 1 false = true ∧ fastPackedPositive row word 65532 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65533 : fastPackedCompare row word 65533 3 false = true ∧ fastPackedPositive row word 65533 3 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65536 : fastPackedCompare row word 65536 3 false = true ∧ fastPackedPositive row word 65536 3 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
