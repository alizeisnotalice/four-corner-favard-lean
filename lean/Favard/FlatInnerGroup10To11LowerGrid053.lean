import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window102403 : fastPackedCompare row word 102403 512 false = true ∧ fastPackedPositive row word 102403 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window102915 : fastPackedCompare row word 102915 512 false = true ∧ fastPackedPositive row word 102915 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window103427 : fastPackedCompare row word 103427 512 false = true ∧ fastPackedPositive row word 103427 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window103939 : fastPackedCompare row word 103939 512 false = true ∧ fastPackedPositive row word 103939 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
