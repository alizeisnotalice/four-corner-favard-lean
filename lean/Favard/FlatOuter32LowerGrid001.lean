import Favard.FlatOuter32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuter32Lower
open FlatLanes

theorem window6161 : fastPackedCompare row word 6161 1024 false = true ∧ fastPackedPositive row word 6161 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window7185 : fastPackedCompare row word 7185 1024 false = true ∧ fastPackedPositive row word 7185 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window8209 : fastPackedCompare row word 8209 1024 false = true ∧ fastPackedPositive row word 8209 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window9233 : fastPackedCompare row word 9233 1024 false = true ∧ fastPackedPositive row word 9233 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window10257 : fastPackedCompare row word 10257 1024 false = true ∧ fastPackedPositive row word 10257 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window11281 : fastPackedCompare row word 11281 1024 false = true ∧ fastPackedPositive row word 11281 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window12305 : fastPackedCompare row word 12305 1024 false = true ∧ fastPackedPositive row word 12305 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window13329 : fastPackedCompare row word 13329 1024 false = true ∧ fastPackedPositive row word 13329 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuter32Lower
