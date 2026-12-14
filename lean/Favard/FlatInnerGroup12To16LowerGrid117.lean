import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window230400 : fastPackedCompare row word 230400 512 false = true ∧ fastPackedPositive row word 230400 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window230912 : fastPackedCompare row word 230912 512 false = true ∧ fastPackedPositive row word 230912 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window231424 : fastPackedCompare row word 231424 512 false = true ∧ fastPackedPositive row word 231424 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window231936 : fastPackedCompare row word 231936 512 false = true ∧ fastPackedPositive row word 231936 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
