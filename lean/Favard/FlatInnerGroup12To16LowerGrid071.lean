import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window137728 : fastPackedCompare row word 137728 512 false = true ∧ fastPackedPositive row word 137728 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window138240 : fastPackedCompare row word 138240 512 false = true ∧ fastPackedPositive row word 138240 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window138752 : fastPackedCompare row word 138752 512 false = true ∧ fastPackedPositive row word 138752 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window139264 : fastPackedCompare row word 139264 512 false = true ∧ fastPackedPositive row word 139264 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
