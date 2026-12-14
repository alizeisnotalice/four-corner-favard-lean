import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window17948 : fastPackedCompare row word 17948 512 false = true ∧ fastPackedPositive row word 17948 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window18460 : fastPackedCompare row word 18460 512 false = true ∧ fastPackedPositive row word 18460 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window18972 : fastPackedCompare row word 18972 512 false = true ∧ fastPackedPositive row word 18972 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window19484 : fastPackedCompare row word 19484 512 false = true ∧ fastPackedPositive row word 19484 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
