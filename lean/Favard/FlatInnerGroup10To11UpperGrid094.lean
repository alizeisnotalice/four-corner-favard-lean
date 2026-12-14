import Favard.FlatInnerGroup10To11Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Upper
open FlatLanes

theorem window184835 : fastPackedCompare row word 184835 512 true = true ∧ fastPackedPositive row word 184835 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window185347 : fastPackedCompare row word 185347 512 true = true ∧ fastPackedPositive row word 185347 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window185859 : fastPackedCompare row word 185859 512 true = true ∧ fastPackedPositive row word 185859 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window186371 : fastPackedCompare row word 186371 512 true = true ∧ fastPackedPositive row word 186371 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Upper
