import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window124430 : fastPackedCompare row word 124430 512 false = true ∧ fastPackedPositive row word 124430 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window124942 : fastPackedCompare row word 124942 512 false = true ∧ fastPackedPositive row word 124942 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window125454 : fastPackedCompare row word 125454 512 false = true ∧ fastPackedPositive row word 125454 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window125966 : fastPackedCompare row word 125966 512 false = true ∧ fastPackedPositive row word 125966 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
