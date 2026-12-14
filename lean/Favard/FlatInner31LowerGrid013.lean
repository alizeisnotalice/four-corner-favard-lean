import Favard.FlatInner31Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInner31Lower
open FlatLanes

theorem window97296 : fastPackedCompare row word 97296 1000 false = true ∧ fastPackedPositive row word 97296 1000 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98296 : fastPackedCompare row word 98296 1 false = true ∧ fastPackedPositive row word 98296 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98297 : fastPackedCompare row word 98297 14 false = true ∧ fastPackedPositive row word 98297 14 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98311 : fastPackedCompare row word 98311 1 false = true ∧ fastPackedPositive row word 98311 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window98312 : fastPackedCompare row word 98312 1024 false = true ∧ fastPackedPositive row word 98312 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window99336 : fastPackedCompare row word 99336 1024 false = true ∧ fastPackedPositive row word 99336 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window100360 : fastPackedCompare row word 100360 1024 false = true ∧ fastPackedPositive row word 100360 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window101384 : fastPackedCompare row word 101384 1024 false = true ∧ fastPackedPositive row word 101384 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInner31Lower
