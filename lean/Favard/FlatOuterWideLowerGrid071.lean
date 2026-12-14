import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window112142 : fastPackedCompare row word 112142 512 false = true ∧ fastPackedPositive row word 112142 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window112654 : fastPackedCompare row word 112654 512 false = true ∧ fastPackedPositive row word 112654 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window113166 : fastPackedCompare row word 113166 512 false = true ∧ fastPackedPositive row word 113166 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window113678 : fastPackedCompare row word 113678 512 false = true ∧ fastPackedPositive row word 113678 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
