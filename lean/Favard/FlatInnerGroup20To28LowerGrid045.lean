import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window81934 : fastPackedCompare row word 81934 512 false = true ∧ fastPackedPositive row word 81934 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window82446 : fastPackedCompare row word 82446 512 false = true ∧ fastPackedPositive row word 82446 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window82958 : fastPackedCompare row word 82958 512 false = true ∧ fastPackedPositive row word 82958 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window83470 : fastPackedCompare row word 83470 512 false = true ∧ fastPackedPositive row word 83470 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
