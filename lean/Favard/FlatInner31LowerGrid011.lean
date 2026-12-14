import Favard.FlatInner31Lower
import Favard.BalancedFlatPackedKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatInner31Lower
open FlatLanes

theorem window80912 : fastPackedCompare row word 80912 1024 false = true ∧ fastPackedPositive row word 80912 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window81936 : fastPackedCompare row word 81936 1024 false = true ∧ fastPackedPositive row word 81936 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window82960 : fastPackedCompare row word 82960 1024 false = true ∧ fastPackedPositive row word 82960 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window83984 : fastPackedCompare row word 83984 1024 false = true ∧ fastPackedPositive row word 83984 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window85008 : fastPackedCompare row word 85008 1024 false = true ∧ fastPackedPositive row word 85008 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window86032 : fastPackedCompare row word 86032 1024 false = true ∧ fastPackedPositive row word 86032 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window87056 : fastPackedCompare row word 87056 1024 false = true ∧ fastPackedPositive row word 87056 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
theorem window88080 : fastPackedCompare row word 88080 1024 false = true ∧ fastPackedPositive row word 88080 1024 false = true := ⟨by decide +kernel, by decide +kernel⟩
end Favard.BalancedRows.FlatInner31Lower
