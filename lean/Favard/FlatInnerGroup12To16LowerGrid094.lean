import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window183300 : fastPackedCompare row word 183300 512 false = true ∧ fastPackedPositive row word 183300 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window183812 : fastPackedCompare row word 183812 512 false = true ∧ fastPackedPositive row word 183812 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window184324 : fastPackedCompare row word 184324 512 false = true ∧ fastPackedPositive row word 184324 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window184836 : fastPackedCompare row word 184836 512 false = true ∧ fastPackedPositive row word 184836 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
