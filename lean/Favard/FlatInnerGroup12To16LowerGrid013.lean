import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window25096 : fastPackedCompare row word 25096 512 false = true ∧ fastPackedPositive row word 25096 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window25608 : fastPackedCompare row word 25608 512 false = true ∧ fastPackedPositive row word 25608 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window26120 : fastPackedCompare row word 26120 512 false = true ∧ fastPackedPositive row word 26120 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window26632 : fastPackedCompare row word 26632 512 false = true ∧ fastPackedPositive row word 26632 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
