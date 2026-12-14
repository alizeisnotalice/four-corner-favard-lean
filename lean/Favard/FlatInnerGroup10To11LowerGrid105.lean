import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window207360 : fastPackedCompare row word 207360 512 false = true ∧ fastPackedPositive row word 207360 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window207872 : fastPackedCompare row word 207872 512 false = true ∧ fastPackedPositive row word 207872 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window208384 : fastPackedCompare row word 208384 512 false = true ∧ fastPackedPositive row word 208384 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window208896 : fastPackedCompare row word 208896 512 false = true ∧ fastPackedPositive row word 208896 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
