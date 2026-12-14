import Favard.FlatInner31Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInner31Lower
open FlatLanes

theorem window159744 : fastPackedCompare row word 159744 1024 false = true ∧ fastPackedPositive row word 159744 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window160768 : fastPackedCompare row word 160768 1024 false = true ∧ fastPackedPositive row word 160768 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window161792 : fastPackedCompare row word 161792 1024 false = true ∧ fastPackedPositive row word 161792 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window162816 : fastPackedCompare row word 162816 1016 false = true ∧ fastPackedPositive row word 162816 1016 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163832 : fastPackedCompare row word 163832 1 false = true ∧ fastPackedPositive row word 163832 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163833 : fastPackedCompare row word 163833 14 false = true ∧ fastPackedPositive row word 163833 14 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163847 : fastPackedCompare row word 163847 1 false = true ∧ fastPackedPositive row word 163847 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163848 : fastPackedCompare row word 163848 1024 false = true ∧ fastPackedPositive row word 163848 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInner31Lower
