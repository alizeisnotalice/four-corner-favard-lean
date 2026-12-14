import Favard.FlatOuter32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuter32Lower
open FlatLanes

theorem window126985 : fastPackedCompare row word 126985 1024 false = true ∧ fastPackedPositive row word 126985 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window128009 : fastPackedCompare row word 128009 1024 false = true ∧ fastPackedPositive row word 128009 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window129033 : fastPackedCompare row word 129033 1024 false = true ∧ fastPackedPositive row word 129033 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window130057 : fastPackedCompare row word 130057 1015 false = true ∧ fastPackedPositive row word 130057 1015 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window131072 : fastPackedCompare row word 131072 1024 false = true ∧ fastPackedPositive row word 131072 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window132096 : fastPackedCompare row word 132096 1024 false = true ∧ fastPackedPositive row word 132096 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window133120 : fastPackedCompare row word 133120 1024 false = true ∧ fastPackedPositive row word 133120 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window134144 : fastPackedCompare row word 134144 1024 false = true ∧ fastPackedPositive row word 134144 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuter32Lower
