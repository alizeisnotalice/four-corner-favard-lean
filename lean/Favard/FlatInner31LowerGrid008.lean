import Favard.FlatInner31Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInner31Lower
open FlatLanes

theorem window60424 : fastPackedCompare row word 60424 1024 false = true ∧ fastPackedPositive row word 60424 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window61448 : fastPackedCompare row word 61448 1024 false = true ∧ fastPackedPositive row word 61448 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window62472 : fastPackedCompare row word 62472 1024 false = true ∧ fastPackedPositive row word 62472 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window63496 : fastPackedCompare row word 63496 1024 false = true ∧ fastPackedPositive row word 63496 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window64520 : fastPackedCompare row word 64520 1000 false = true ∧ fastPackedPositive row word 64520 1000 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65520 : fastPackedCompare row word 65520 1 false = true ∧ fastPackedPositive row word 65520 1 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65521 : fastPackedCompare row word 65521 15 false = true ∧ fastPackedPositive row word 65521 15 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window65536 : fastPackedCompare row word 65536 15 false = true ∧ fastPackedPositive row word 65536 15 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInner31Lower
