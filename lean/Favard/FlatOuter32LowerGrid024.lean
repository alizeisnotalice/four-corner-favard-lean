import Favard.FlatOuter32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuter32Lower
open FlatLanes

theorem window181257 : fastPackedCompare row word 181257 1024 false = true ∧ fastPackedPositive row word 181257 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window182281 : fastPackedCompare row word 182281 1024 false = true ∧ fastPackedPositive row word 182281 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window183305 : fastPackedCompare row word 183305 1024 false = true ∧ fastPackedPositive row word 183305 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window184329 : fastPackedCompare row word 184329 1024 false = true ∧ fastPackedPositive row word 184329 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window185353 : fastPackedCompare row word 185353 1024 false = true ∧ fastPackedPositive row word 185353 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window186377 : fastPackedCompare row word 186377 1024 false = true ∧ fastPackedPositive row word 186377 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window187401 : fastPackedCompare row word 187401 1024 false = true ∧ fastPackedPositive row word 187401 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window188425 : fastPackedCompare row word 188425 1024 false = true ∧ fastPackedPositive row word 188425 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuter32Lower
