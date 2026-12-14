import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window246784 : fastPackedCompare row word 246784 512 true = true ∧ fastPackedPositive row word 246784 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window247296 : fastPackedCompare row word 247296 512 true = true ∧ fastPackedPositive row word 247296 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window247808 : fastPackedCompare row word 247808 512 true = true ∧ fastPackedPositive row word 247808 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window248320 : fastPackedCompare row word 248320 512 true = true ∧ fastPackedPositive row word 248320 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
