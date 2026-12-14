import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window162304 : fastPackedCompare row word 162304 512 false = true ∧ fastPackedPositive row word 162304 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window162816 : fastPackedCompare row word 162816 512 false = true ∧ fastPackedPositive row word 162816 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163328 : fastPackedCompare row word 163328 507 false = true ∧ fastPackedPositive row word 163328 507 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window163835 : fastPackedCompare row word 163835 1 false = true ∧ fastPackedPositive row word 163835 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
