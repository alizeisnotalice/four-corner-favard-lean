import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window92168 : fastPackedCompare row word 92168 512 true = true ∧ fastPackedPositive row word 92168 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window92680 : fastPackedCompare row word 92680 512 true = true ∧ fastPackedPositive row word 92680 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window93192 : fastPackedCompare row word 93192 512 true = true ∧ fastPackedPositive row word 93192 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window93704 : fastPackedCompare row word 93704 512 true = true ∧ fastPackedPositive row word 93704 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
