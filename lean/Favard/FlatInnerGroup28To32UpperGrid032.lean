import Favard.FlatInnerGroup28To32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup28To32Upper
open FlatLanes

theorem window62472 : fastPackedCompare row word 62472 512 true = true ∧ fastPackedPositive row word 62472 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window62984 : fastPackedCompare row word 62984 512 true = true ∧ fastPackedPositive row word 62984 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window63496 : fastPackedCompare row word 63496 512 true = true ∧ fastPackedPositive row word 63496 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window64008 : fastPackedCompare row word 64008 512 true = true ∧ fastPackedPositive row word 64008 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup28To32Upper
