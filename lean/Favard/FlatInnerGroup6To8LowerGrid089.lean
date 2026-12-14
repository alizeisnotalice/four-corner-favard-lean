import Favard.FlatInnerGroup6To8Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup6To8Lower
open FlatLanes

theorem window174594 : fastPackedCompare row word 174594 512 false = true ∧ fastPackedPositive row word 174594 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window175106 : fastPackedCompare row word 175106 512 false = true ∧ fastPackedPositive row word 175106 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window175618 : fastPackedCompare row word 175618 512 false = true ∧ fastPackedPositive row word 175618 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window176130 : fastPackedCompare row word 176130 512 false = true ∧ fastPackedPositive row word 176130 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup6To8Lower
