import Favard.FlatInnerGroup11To12Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup11To12Lower
open FlatLanes

theorem window231936 : fastPackedCompare row word 231936 512 false = true ∧ fastPackedPositive row word 231936 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window232448 : fastPackedCompare row word 232448 512 false = true ∧ fastPackedPositive row word 232448 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window232960 : fastPackedCompare row word 232960 512 false = true ∧ fastPackedPositive row word 232960 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window233472 : fastPackedCompare row word 233472 512 false = true ∧ fastPackedPositive row word 233472 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup11To12Lower
