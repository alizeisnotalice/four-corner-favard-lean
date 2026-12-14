import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window183303 : fastPackedCompare row word 183303 512 false = true ∧ fastPackedPositive row word 183303 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window183815 : fastPackedCompare row word 183815 512 false = true ∧ fastPackedPositive row word 183815 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window184327 : fastPackedCompare row word 184327 512 false = true ∧ fastPackedPositive row word 184327 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window184839 : fastPackedCompare row word 184839 512 false = true ∧ fastPackedPositive row word 184839 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
