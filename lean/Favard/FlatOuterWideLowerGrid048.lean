import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window71708 : fastPackedCompare row word 71708 512 false = true ∧ fastPackedPositive row word 71708 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window72220 : fastPackedCompare row word 72220 512 false = true ∧ fastPackedPositive row word 72220 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window72732 : fastPackedCompare row word 72732 512 false = true ∧ fastPackedPositive row word 72732 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window73244 : fastPackedCompare row word 73244 512 false = true ∧ fastPackedPositive row word 73244 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
