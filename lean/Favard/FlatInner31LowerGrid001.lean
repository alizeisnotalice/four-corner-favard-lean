import Favard.FlatInner31Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInner31Lower
open FlatLanes

theorem window6160 : fastPackedCompare row word 6160 1024 false = true ∧ fastPackedPositive row word 6160 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window7184 : fastPackedCompare row word 7184 1024 false = true ∧ fastPackedPositive row word 7184 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window8208 : fastPackedCompare row word 8208 1024 false = true ∧ fastPackedPositive row word 8208 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window9232 : fastPackedCompare row word 9232 1024 false = true ∧ fastPackedPositive row word 9232 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window10256 : fastPackedCompare row word 10256 1024 false = true ∧ fastPackedPositive row word 10256 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window11280 : fastPackedCompare row word 11280 1024 false = true ∧ fastPackedPositive row word 11280 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window12304 : fastPackedCompare row word 12304 1024 false = true ∧ fastPackedPositive row word 12304 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window13328 : fastPackedCompare row word 13328 1024 false = true ∧ fastPackedPositive row word 13328 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInner31Lower
