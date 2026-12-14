import Favard.FlatInner31Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInner31Lower
open FlatLanes

theorem window230400 : fastPackedCompare row word 230400 1024 false = true ∧ fastPackedPositive row word 230400 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window231424 : fastPackedCompare row word 231424 1024 false = true ∧ fastPackedPositive row word 231424 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window232448 : fastPackedCompare row word 232448 1024 false = true ∧ fastPackedPositive row word 232448 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window233472 : fastPackedCompare row word 233472 1024 false = true ∧ fastPackedPositive row word 233472 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window234496 : fastPackedCompare row word 234496 1024 false = true ∧ fastPackedPositive row word 234496 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window235520 : fastPackedCompare row word 235520 1024 false = true ∧ fastPackedPositive row word 235520 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window236544 : fastPackedCompare row word 236544 1024 false = true ∧ fastPackedPositive row word 236544 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window237568 : fastPackedCompare row word 237568 1024 false = true ∧ fastPackedPositive row word 237568 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInner31Lower
