import Favard.FlatOuter32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuter32Lower
open FlatLanes

theorem window60425 : fastPackedCompare row word 60425 1024 false = true ∧ fastPackedPositive row word 60425 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window61449 : fastPackedCompare row word 61449 1024 false = true ∧ fastPackedPositive row word 61449 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window62473 : fastPackedCompare row word 62473 1024 false = true ∧ fastPackedPositive row word 62473 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window63497 : fastPackedCompare row word 63497 1024 false = true ∧ fastPackedPositive row word 63497 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window64521 : fastPackedCompare row word 64521 998 false = true ∧ fastPackedPositive row word 64521 998 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65519 : fastPackedCompare row word 65519 1 false = true ∧ fastPackedPositive row word 65519 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65520 : fastPackedCompare row word 65520 16 false = true ∧ fastPackedPositive row word 65520 16 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65536 : fastPackedCompare row word 65536 16 false = true ∧ fastPackedPositive row word 65536 16 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuter32Lower
