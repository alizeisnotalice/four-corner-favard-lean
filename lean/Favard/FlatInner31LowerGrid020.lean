import Favard.FlatInner31Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInner31Lower
open FlatLanes

theorem window151552 : fastPackedCompare row word 151552 1024 false = true ∧ fastPackedPositive row word 151552 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window152576 : fastPackedCompare row word 152576 1024 false = true ∧ fastPackedPositive row word 152576 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window153600 : fastPackedCompare row word 153600 1024 false = true ∧ fastPackedPositive row word 153600 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window154624 : fastPackedCompare row word 154624 1024 false = true ∧ fastPackedPositive row word 154624 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window155648 : fastPackedCompare row word 155648 1024 false = true ∧ fastPackedPositive row word 155648 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window156672 : fastPackedCompare row word 156672 1024 false = true ∧ fastPackedPositive row word 156672 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window157696 : fastPackedCompare row word 157696 1024 false = true ∧ fastPackedPositive row word 157696 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window158720 : fastPackedCompare row word 158720 1024 false = true ∧ fastPackedPositive row word 158720 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInner31Lower
