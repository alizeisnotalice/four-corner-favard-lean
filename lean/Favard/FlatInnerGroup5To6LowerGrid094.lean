import Favard.FlatInnerGroup5To6Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup5To6Lower
open FlatLanes

theorem window184834 : fastPackedCompare row word 184834 512 false = true ∧ fastPackedPositive row word 184834 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window185346 : fastPackedCompare row word 185346 512 false = true ∧ fastPackedPositive row word 185346 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window185858 : fastPackedCompare row word 185858 512 false = true ∧ fastPackedPositive row word 185858 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window186370 : fastPackedCompare row word 186370 512 false = true ∧ fastPackedPositive row word 186370 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup5To6Lower
