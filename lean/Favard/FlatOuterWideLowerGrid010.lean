import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window13852 : fastPackedCompare row word 13852 512 false = true ∧ fastPackedPositive row word 13852 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window14364 : fastPackedCompare row word 14364 512 false = true ∧ fastPackedPositive row word 14364 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window14876 : fastPackedCompare row word 14876 512 false = true ∧ fastPackedPositive row word 14876 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window15388 : fastPackedCompare row word 15388 512 false = true ∧ fastPackedPositive row word 15388 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
