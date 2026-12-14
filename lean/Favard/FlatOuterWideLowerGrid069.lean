import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window108046 : fastPackedCompare row word 108046 512 false = true ∧ fastPackedPositive row word 108046 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window108558 : fastPackedCompare row word 108558 512 false = true ∧ fastPackedPositive row word 108558 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window109070 : fastPackedCompare row word 109070 512 false = true ∧ fastPackedPositive row word 109070 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window109582 : fastPackedCompare row word 109582 512 false = true ∧ fastPackedPositive row word 109582 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
