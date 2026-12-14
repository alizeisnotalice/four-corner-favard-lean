import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window33796 : fastPackedCompare row word 33796 512 true = true ∧ fastPackedPositive row word 33796 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window34308 : fastPackedCompare row word 34308 512 true = true ∧ fastPackedPositive row word 34308 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window34820 : fastPackedCompare row word 34820 512 true = true ∧ fastPackedPositive row word 34820 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window35332 : fastPackedCompare row word 35332 512 true = true ∧ fastPackedPositive row word 35332 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
