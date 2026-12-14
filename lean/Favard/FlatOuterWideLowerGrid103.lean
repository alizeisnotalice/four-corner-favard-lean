import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window171022 : fastPackedCompare row word 171022 512 false = true ∧ fastPackedPositive row word 171022 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window171534 : fastPackedCompare row word 171534 512 false = true ∧ fastPackedPositive row word 171534 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window172046 : fastPackedCompare row word 172046 512 false = true ∧ fastPackedPositive row word 172046 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window172558 : fastPackedCompare row word 172558 512 false = true ∧ fastPackedPositive row word 172558 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
