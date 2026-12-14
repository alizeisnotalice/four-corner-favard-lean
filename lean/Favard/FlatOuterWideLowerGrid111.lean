import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window187406 : fastPackedCompare row word 187406 512 false = true ∧ fastPackedPositive row word 187406 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window187918 : fastPackedCompare row word 187918 512 false = true ∧ fastPackedPositive row word 187918 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window188430 : fastPackedCompare row word 188430 512 false = true ∧ fastPackedPositive row word 188430 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window188942 : fastPackedCompare row word 188942 512 false = true ∧ fastPackedPositive row word 188942 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
