import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window189454 : fastPackedCompare row word 189454 512 false = true ∧ fastPackedPositive row word 189454 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window189966 : fastPackedCompare row word 189966 512 false = true ∧ fastPackedPositive row word 189966 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window190478 : fastPackedCompare row word 190478 512 false = true ∧ fastPackedPositive row word 190478 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window190990 : fastPackedCompare row word 190990 512 false = true ∧ fastPackedPositive row word 190990 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
