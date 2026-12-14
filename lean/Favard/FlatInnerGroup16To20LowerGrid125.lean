import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window246784 : fastPackedCompare row word 246784 512 false = true ∧ fastPackedPositive row word 246784 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window247296 : fastPackedCompare row word 247296 512 false = true ∧ fastPackedPositive row word 247296 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window247808 : fastPackedCompare row word 247808 512 false = true ∧ fastPackedPositive row word 247808 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window248320 : fastPackedCompare row word 248320 512 false = true ∧ fastPackedPositive row word 248320 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
