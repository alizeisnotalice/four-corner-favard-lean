import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window166916 : fastPackedCompare row word 166916 512 false = true ∧ fastPackedPositive row word 166916 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window167428 : fastPackedCompare row word 167428 512 false = true ∧ fastPackedPositive row word 167428 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window167940 : fastPackedCompare row word 167940 512 false = true ∧ fastPackedPositive row word 167940 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window168452 : fastPackedCompare row word 168452 512 false = true ∧ fastPackedPositive row word 168452 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
