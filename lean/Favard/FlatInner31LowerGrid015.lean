import Favard.FlatInner31Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInner31Lower
open FlatLanes

theorem window110600 : fastPackedCompare row word 110600 1024 false = true ∧ fastPackedPositive row word 110600 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window111624 : fastPackedCompare row word 111624 1024 false = true ∧ fastPackedPositive row word 111624 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window112648 : fastPackedCompare row word 112648 1024 false = true ∧ fastPackedPositive row word 112648 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window113672 : fastPackedCompare row word 113672 1024 false = true ∧ fastPackedPositive row word 113672 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window114696 : fastPackedCompare row word 114696 1024 false = true ∧ fastPackedPositive row word 114696 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window115720 : fastPackedCompare row word 115720 1024 false = true ∧ fastPackedPositive row word 115720 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window116744 : fastPackedCompare row word 116744 1024 false = true ∧ fastPackedPositive row word 116744 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window117768 : fastPackedCompare row word 117768 1024 false = true ∧ fastPackedPositive row word 117768 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInner31Lower
