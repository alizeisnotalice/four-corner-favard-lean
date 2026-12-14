import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window232448 : fastPackedCompare row word 232448 512 false = true ∧ fastPackedPositive row word 232448 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window232960 : fastPackedCompare row word 232960 512 false = true ∧ fastPackedPositive row word 232960 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window233472 : fastPackedCompare row word 233472 512 false = true ∧ fastPackedPositive row word 233472 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window233984 : fastPackedCompare row word 233984 512 false = true ∧ fastPackedPositive row word 233984 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
