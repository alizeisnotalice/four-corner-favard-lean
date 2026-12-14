import Favard.FlatInnerGroup16To20Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Lower
open FlatLanes

theorem window4618 : fastPackedCompare row word 4618 512 false = true ∧ fastPackedPositive row word 4618 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window5130 : fastPackedCompare row word 5130 512 false = true ∧ fastPackedPositive row word 5130 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window5642 : fastPackedCompare row word 5642 512 false = true ∧ fastPackedPositive row word 5642 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window6154 : fastPackedCompare row word 6154 512 false = true ∧ fastPackedPositive row word 6154 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Lower
