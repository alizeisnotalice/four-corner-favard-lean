import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window123396 : fastPackedCompare row word 123396 512 false = true ∧ fastPackedPositive row word 123396 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window123908 : fastPackedCompare row word 123908 512 false = true ∧ fastPackedPositive row word 123908 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window124420 : fastPackedCompare row word 124420 512 false = true ∧ fastPackedPositive row word 124420 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window124932 : fastPackedCompare row word 124932 512 false = true ∧ fastPackedPositive row word 124932 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
