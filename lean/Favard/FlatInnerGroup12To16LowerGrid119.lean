import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window234496 : fastPackedCompare row word 234496 512 false = true ∧ fastPackedPositive row word 234496 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window235008 : fastPackedCompare row word 235008 512 false = true ∧ fastPackedPositive row word 235008 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window235520 : fastPackedCompare row word 235520 512 false = true ∧ fastPackedPositive row word 235520 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window236032 : fastPackedCompare row word 236032 512 false = true ∧ fastPackedPositive row word 236032 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
