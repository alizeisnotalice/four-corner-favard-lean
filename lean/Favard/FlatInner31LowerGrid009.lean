import Favard.FlatInner31Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInner31Lower
open FlatLanes

theorem window65551 : fastPackedCompare row word 65551 1 false = true ∧ fastPackedPositive row word 65551 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65552 : fastPackedCompare row word 65552 1024 false = true ∧ fastPackedPositive row word 65552 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window66576 : fastPackedCompare row word 66576 1024 false = true ∧ fastPackedPositive row word 66576 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window67600 : fastPackedCompare row word 67600 1024 false = true ∧ fastPackedPositive row word 67600 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window68624 : fastPackedCompare row word 68624 1024 false = true ∧ fastPackedPositive row word 68624 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window69648 : fastPackedCompare row word 69648 1024 false = true ∧ fastPackedPositive row word 69648 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window70672 : fastPackedCompare row word 70672 1024 false = true ∧ fastPackedPositive row word 70672 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window71696 : fastPackedCompare row word 71696 1024 false = true ∧ fastPackedPositive row word 71696 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInner31Lower
