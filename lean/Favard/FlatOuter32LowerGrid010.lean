import Favard.FlatOuter32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuter32Lower
open FlatLanes

theorem window72721 : fastPackedCompare row word 72721 1024 false = true ∧ fastPackedPositive row word 72721 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window73745 : fastPackedCompare row word 73745 1024 false = true ∧ fastPackedPositive row word 73745 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window74769 : fastPackedCompare row word 74769 1024 false = true ∧ fastPackedPositive row word 74769 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window75793 : fastPackedCompare row word 75793 1024 false = true ∧ fastPackedPositive row word 75793 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window76817 : fastPackedCompare row word 76817 1024 false = true ∧ fastPackedPositive row word 76817 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window77841 : fastPackedCompare row word 77841 1024 false = true ∧ fastPackedPositive row word 77841 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window78865 : fastPackedCompare row word 78865 1024 false = true ∧ fastPackedPositive row word 78865 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window79889 : fastPackedCompare row word 79889 1024 false = true ∧ fastPackedPositive row word 79889 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuter32Lower
