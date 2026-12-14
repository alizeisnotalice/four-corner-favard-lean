import Favard.FlatOuter32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuter32Lower
open FlatLanes

theorem window164873 : fastPackedCompare row word 164873 1024 false = true ∧ fastPackedPositive row word 164873 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window165897 : fastPackedCompare row word 165897 1024 false = true ∧ fastPackedPositive row word 165897 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window166921 : fastPackedCompare row word 166921 1024 false = true ∧ fastPackedPositive row word 166921 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window167945 : fastPackedCompare row word 167945 1024 false = true ∧ fastPackedPositive row word 167945 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window168969 : fastPackedCompare row word 168969 1024 false = true ∧ fastPackedPositive row word 168969 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window169993 : fastPackedCompare row word 169993 1024 false = true ∧ fastPackedPositive row word 169993 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window171017 : fastPackedCompare row word 171017 1024 false = true ∧ fastPackedPositive row word 171017 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window172041 : fastPackedCompare row word 172041 1024 false = true ∧ fastPackedPositive row word 172041 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuter32Lower
