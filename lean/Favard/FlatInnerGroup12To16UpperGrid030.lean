import Favard.FlatInnerGroup12To16Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Upper
open FlatLanes

theorem window58372 : fastPackedCompare row word 58372 512 true = true ∧ fastPackedPositive row word 58372 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window58884 : fastPackedCompare row word 58884 512 true = true ∧ fastPackedPositive row word 58884 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window59396 : fastPackedCompare row word 59396 512 true = true ∧ fastPackedPositive row word 59396 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window59908 : fastPackedCompare row word 59908 512 true = true ∧ fastPackedPositive row word 59908 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Upper
