import Favard.FlatInnerGroup11To12Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Upper
open FlatLanes

theorem window15366 : fastPackedCompare row word 15366 512 true = true ∧ fastPackedPositive row word 15366 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window15878 : fastPackedCompare row word 15878 512 true = true ∧ fastPackedPositive row word 15878 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window16390 : fastPackedCompare row word 16390 512 true = true ∧ fastPackedPositive row word 16390 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window16902 : fastPackedCompare row word 16902 512 true = true ∧ fastPackedPositive row word 16902 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Upper
