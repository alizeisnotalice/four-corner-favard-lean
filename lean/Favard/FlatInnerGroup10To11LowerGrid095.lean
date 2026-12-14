import Favard.FlatInnerGroup10To11Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInnerGroup10To11Lower
open FlatLanes

theorem window186883 : fastPackedCompare row word 186883 512 false = true ∧ fastPackedPositive row word 186883 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window187395 : fastPackedCompare row word 187395 512 false = true ∧ fastPackedPositive row word 187395 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window187907 : fastPackedCompare row word 187907 512 false = true ∧ fastPackedPositive row word 187907 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window188419 : fastPackedCompare row word 188419 512 false = true ∧ fastPackedPositive row word 188419 512 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInnerGroup10To11Lower
