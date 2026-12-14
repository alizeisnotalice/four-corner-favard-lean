import Favard.FlatOuter32Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuter32Lower
open FlatLanes

theorem window110601 : fastPackedCompare row word 110601 1024 false = true ∧ fastPackedPositive row word 110601 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window111625 : fastPackedCompare row word 111625 1024 false = true ∧ fastPackedPositive row word 111625 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window112649 : fastPackedCompare row word 112649 1024 false = true ∧ fastPackedPositive row word 112649 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window113673 : fastPackedCompare row word 113673 1024 false = true ∧ fastPackedPositive row word 113673 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window114697 : fastPackedCompare row word 114697 1024 false = true ∧ fastPackedPositive row word 114697 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window115721 : fastPackedCompare row word 115721 1024 false = true ∧ fastPackedPositive row word 115721 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window116745 : fastPackedCompare row word 116745 1024 false = true ∧ fastPackedPositive row word 116745 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window117769 : fastPackedCompare row word 117769 1024 false = true ∧ fastPackedPositive row word 117769 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuter32Lower
