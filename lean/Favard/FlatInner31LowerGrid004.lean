import Favard.FlatInner31Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInner31Lower
open FlatLanes

theorem window30736 : fastPackedCompare row word 30736 1024 false = true ∧ fastPackedPositive row word 30736 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window31760 : fastPackedCompare row word 31760 1000 false = true ∧ fastPackedPositive row word 31760 1000 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32760 : fastPackedCompare row word 32760 1 false = true ∧ fastPackedPositive row word 32760 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32761 : fastPackedCompare row word 32761 14 false = true ∧ fastPackedPositive row word 32761 14 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32775 : fastPackedCompare row word 32775 1 false = true ∧ fastPackedPositive row word 32775 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window32776 : fastPackedCompare row word 32776 1024 false = true ∧ fastPackedPositive row word 32776 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window33800 : fastPackedCompare row word 33800 1024 false = true ∧ fastPackedPositive row word 33800 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window34824 : fastPackedCompare row word 34824 1024 false = true ∧ fastPackedPositive row word 34824 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInner31Lower
