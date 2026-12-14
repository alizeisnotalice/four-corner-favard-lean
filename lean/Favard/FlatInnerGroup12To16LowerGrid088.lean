import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window171012 : fastPackedCompare row word 171012 512 false = true ∧ fastPackedPositive row word 171012 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window171524 : fastPackedCompare row word 171524 512 false = true ∧ fastPackedPositive row word 171524 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window172036 : fastPackedCompare row word 172036 512 false = true ∧ fastPackedPositive row word 172036 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window172548 : fastPackedCompare row word 172548 512 false = true ∧ fastPackedPositive row word 172548 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
