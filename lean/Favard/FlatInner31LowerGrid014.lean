import Favard.FlatInner31Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInner31Lower
open FlatLanes

theorem window102408 : fastPackedCompare row word 102408 1024 false = true ∧ fastPackedPositive row word 102408 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window103432 : fastPackedCompare row word 103432 1024 false = true ∧ fastPackedPositive row word 103432 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window104456 : fastPackedCompare row word 104456 1024 false = true ∧ fastPackedPositive row word 104456 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window105480 : fastPackedCompare row word 105480 1024 false = true ∧ fastPackedPositive row word 105480 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window106504 : fastPackedCompare row word 106504 1024 false = true ∧ fastPackedPositive row word 106504 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window107528 : fastPackedCompare row word 107528 1024 false = true ∧ fastPackedPositive row word 107528 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window108552 : fastPackedCompare row word 108552 1024 false = true ∧ fastPackedPositive row word 108552 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window109576 : fastPackedCompare row word 109576 1024 false = true ∧ fastPackedPositive row word 109576 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInner31Lower
