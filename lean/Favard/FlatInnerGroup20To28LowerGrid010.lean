import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window17934 : fastPackedCompare row word 17934 512 false = true ∧ fastPackedPositive row word 17934 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window18446 : fastPackedCompare row word 18446 512 false = true ∧ fastPackedPositive row word 18446 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window18958 : fastPackedCompare row word 18958 512 false = true ∧ fastPackedPositive row word 18958 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window19470 : fastPackedCompare row word 19470 512 false = true ∧ fastPackedPositive row word 19470 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
