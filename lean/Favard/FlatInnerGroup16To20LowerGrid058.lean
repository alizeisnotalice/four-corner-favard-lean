import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window111109 : fastPackedCompare row word 111109 512 false = true ∧ fastPackedPositive row word 111109 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window111621 : fastPackedCompare row word 111621 512 false = true ∧ fastPackedPositive row word 111621 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window112133 : fastPackedCompare row word 112133 512 false = true ∧ fastPackedPositive row word 112133 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window112645 : fastPackedCompare row word 112645 512 false = true ∧ fastPackedPositive row word 112645 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
