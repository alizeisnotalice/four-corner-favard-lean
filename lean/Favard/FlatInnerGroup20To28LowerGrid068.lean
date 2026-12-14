import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window126471 : fastPackedCompare row word 126471 512 false = true ∧ fastPackedPositive row word 126471 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window126983 : fastPackedCompare row word 126983 512 false = true ∧ fastPackedPositive row word 126983 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window127495 : fastPackedCompare row word 127495 512 false = true ∧ fastPackedPositive row word 127495 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window128007 : fastPackedCompare row word 128007 512 false = true ∧ fastPackedPositive row word 128007 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
