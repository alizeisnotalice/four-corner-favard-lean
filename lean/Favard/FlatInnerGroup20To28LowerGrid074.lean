import Favard.FlatInnerGroup20To28Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup20To28Lower
open FlatLanes

theorem window138752 : fastPackedCompare row word 138752 512 false = true ∧ fastPackedPositive row word 138752 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window139264 : fastPackedCompare row word 139264 512 false = true ∧ fastPackedPositive row word 139264 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window139776 : fastPackedCompare row word 139776 512 false = true ∧ fastPackedPositive row word 139776 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window140288 : fastPackedCompare row word 140288 512 false = true ∧ fastPackedPositive row word 140288 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup20To28Lower
