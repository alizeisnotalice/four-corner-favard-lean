import Favard.FlatInnerGroup16To20Upper
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup16To20Upper
open FlatLanes

theorem window171013 : fastPackedCompare row word 171013 512 true = true ∧ fastPackedPositive row word 171013 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window171525 : fastPackedCompare row word 171525 512 true = true ∧ fastPackedPositive row word 171525 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window172037 : fastPackedCompare row word 172037 512 true = true ∧ fastPackedPositive row word 172037 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window172549 : fastPackedCompare row word 172549 512 true = true ∧ fastPackedPositive row word 172549 512 true = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup16To20Upper
