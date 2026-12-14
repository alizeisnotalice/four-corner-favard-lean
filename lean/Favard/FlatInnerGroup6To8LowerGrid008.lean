import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window15364 : fastPackedCompare row word 15364 512 false = true ∧ fastPackedPositive row word 15364 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window15876 : fastPackedCompare row word 15876 512 false = true ∧ fastPackedPositive row word 15876 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window16388 : fastPackedCompare row word 16388 512 false = true ∧ fastPackedPositive row word 16388 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window16900 : fastPackedCompare row word 16900 512 false = true ∧ fastPackedPositive row word 16900 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
