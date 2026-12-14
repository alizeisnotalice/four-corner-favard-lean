import Favard.FlatOuter32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuter32Lower
open FlatLanes

theorem window52233 : fastPackedCompare row word 52233 1024 false = true ∧ fastPackedPositive row word 52233 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window53257 : fastPackedCompare row word 53257 1024 false = true ∧ fastPackedPositive row word 53257 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window54281 : fastPackedCompare row word 54281 1024 false = true ∧ fastPackedPositive row word 54281 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window55305 : fastPackedCompare row word 55305 1024 false = true ∧ fastPackedPositive row word 55305 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window56329 : fastPackedCompare row word 56329 1024 false = true ∧ fastPackedPositive row word 56329 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window57353 : fastPackedCompare row word 57353 1024 false = true ∧ fastPackedPositive row word 57353 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window58377 : fastPackedCompare row word 58377 1024 false = true ∧ fastPackedPositive row word 58377 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window59401 : fastPackedCompare row word 59401 1024 false = true ∧ fastPackedPositive row word 59401 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuter32Lower
