import Favard.FlatOuter32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuter32Lower
open FlatLanes

theorem window197632 : fastPackedCompare row word 197632 1024 false = true ∧ fastPackedPositive row word 197632 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window198656 : fastPackedCompare row word 198656 1024 false = true ∧ fastPackedPositive row word 198656 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window199680 : fastPackedCompare row word 199680 1024 false = true ∧ fastPackedPositive row word 199680 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window200704 : fastPackedCompare row word 200704 1024 false = true ∧ fastPackedPositive row word 200704 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window201728 : fastPackedCompare row word 201728 1024 false = true ∧ fastPackedPositive row word 201728 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window202752 : fastPackedCompare row word 202752 1024 false = true ∧ fastPackedPositive row word 202752 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window203776 : fastPackedCompare row word 203776 1024 false = true ∧ fastPackedPositive row word 203776 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window204800 : fastPackedCompare row word 204800 1024 false = true ∧ fastPackedPositive row word 204800 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuter32Lower
