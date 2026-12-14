import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window187399 : fastPackedCompare row word 187399 512 false = true ∧ fastPackedPositive row word 187399 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window187911 : fastPackedCompare row word 187911 512 false = true ∧ fastPackedPositive row word 187911 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window188423 : fastPackedCompare row word 188423 512 false = true ∧ fastPackedPositive row word 188423 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window188935 : fastPackedCompare row word 188935 512 false = true ∧ fastPackedPositive row word 188935 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
