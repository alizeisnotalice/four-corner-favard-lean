import Favard.FlatOuter32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuter32Upper
open FlatLanes

theorem window30737 : fastPackedCompare row word 30737 1024 true = true ∧ fastPackedPositive row word 30737 1024 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window31761 : fastPackedCompare row word 31761 998 true = true ∧ fastPackedPositive row word 31761 998 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32759 : fastPackedCompare row word 32759 1 true = true ∧ fastPackedPositive row word 32759 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32760 : fastPackedCompare row word 32760 16 true = true ∧ fastPackedPositive row word 32760 16 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32776 : fastPackedCompare row word 32776 1 true = true ∧ fastPackedPositive row word 32776 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32777 : fastPackedCompare row word 32777 1024 true = true ∧ fastPackedPositive row word 32777 1024 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window33801 : fastPackedCompare row word 33801 1024 true = true ∧ fastPackedPositive row word 33801 1024 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window34825 : fastPackedCompare row word 34825 1024 true = true ∧ fastPackedPositive row word 34825 1024 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuter32Upper
