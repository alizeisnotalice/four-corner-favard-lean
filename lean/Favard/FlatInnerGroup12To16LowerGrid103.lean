import Favard.FlatInnerGroup12To16Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup12To16Lower
open FlatLanes

theorem window201728 : fastPackedCompare row word 201728 512 false = true ∧ fastPackedPositive row word 201728 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window202240 : fastPackedCompare row word 202240 512 false = true ∧ fastPackedPositive row word 202240 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window202752 : fastPackedCompare row word 202752 512 false = true ∧ fastPackedPositive row word 202752 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window203264 : fastPackedCompare row word 203264 512 false = true ∧ fastPackedPositive row word 203264 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup12To16Lower
