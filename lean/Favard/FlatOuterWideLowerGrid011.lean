import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window15900 : fastPackedCompare row word 15900 512 false = true ∧ fastPackedPositive row word 15900 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window16412 : fastPackedCompare row word 16412 512 false = true ∧ fastPackedPositive row word 16412 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window16924 : fastPackedCompare row word 16924 512 false = true ∧ fastPackedPositive row word 16924 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window17436 : fastPackedCompare row word 17436 512 false = true ∧ fastPackedPositive row word 17436 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
