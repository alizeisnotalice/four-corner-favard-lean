import Favard.FlatOuter32Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuter32Upper
open FlatLanes

theorem window159744 : fastPackedCompare row word 159744 1024 true = true ∧ fastPackedPositive row word 159744 1024 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window160768 : fastPackedCompare row word 160768 1024 true = true ∧ fastPackedPositive row word 160768 1024 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window161792 : fastPackedCompare row word 161792 1024 true = true ∧ fastPackedPositive row word 161792 1024 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window162816 : fastPackedCompare row word 162816 1015 true = true ∧ fastPackedPositive row word 162816 1015 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163831 : fastPackedCompare row word 163831 1 true = true ∧ fastPackedPositive row word 163831 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163832 : fastPackedCompare row word 163832 16 true = true ∧ fastPackedPositive row word 163832 16 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163848 : fastPackedCompare row word 163848 1 true = true ∧ fastPackedPositive row word 163848 1 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163849 : fastPackedCompare row word 163849 1024 true = true ∧ fastPackedPositive row word 163849 1024 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuter32Upper
