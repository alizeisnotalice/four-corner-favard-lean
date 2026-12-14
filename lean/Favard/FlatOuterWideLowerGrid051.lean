import Favard.FlatOuterWideLower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatOuterWideLower
open FlatLanes

theorem window77852 : fastPackedCompare row word 77852 512 false = true ∧ fastPackedPositive row word 77852 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window78364 : fastPackedCompare row word 78364 512 false = true ∧ fastPackedPositive row word 78364 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window78876 : fastPackedCompare row word 78876 512 false = true ∧ fastPackedPositive row word 78876 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window79388 : fastPackedCompare row word 79388 512 false = true ∧ fastPackedPositive row word 79388 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatOuterWideLower
