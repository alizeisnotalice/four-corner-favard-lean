import Favard.FlatInnerGroup10To11Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Upper
open FlatLanes

theorem window42499 : fastPackedCompare row word 42499 512 true = true ∧ fastPackedPositive row word 42499 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window43011 : fastPackedCompare row word 43011 512 true = true ∧ fastPackedPositive row word 43011 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window43523 : fastPackedCompare row word 43523 512 true = true ∧ fastPackedPositive row word 43523 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window44035 : fastPackedCompare row word 44035 512 true = true ∧ fastPackedPositive row word 44035 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Upper
