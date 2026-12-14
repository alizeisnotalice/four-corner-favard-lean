import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window248832 : fastPackedCompare row word 248832 512 false = true ∧ fastPackedPositive row word 248832 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window249344 : fastPackedCompare row word 249344 512 false = true ∧ fastPackedPositive row word 249344 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window249856 : fastPackedCompare row word 249856 512 false = true ∧ fastPackedPositive row word 249856 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window250368 : fastPackedCompare row word 250368 512 false = true ∧ fastPackedPositive row word 250368 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
