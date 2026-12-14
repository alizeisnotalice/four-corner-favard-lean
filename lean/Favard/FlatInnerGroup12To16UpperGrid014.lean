import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window27144 : fastPackedCompare row word 27144 512 true = true ∧ fastPackedPositive row word 27144 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window27656 : fastPackedCompare row word 27656 512 true = true ∧ fastPackedPositive row word 27656 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window28168 : fastPackedCompare row word 28168 512 true = true ∧ fastPackedPositive row word 28168 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window28680 : fastPackedCompare row word 28680 512 true = true ∧ fastPackedPositive row word 28680 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
