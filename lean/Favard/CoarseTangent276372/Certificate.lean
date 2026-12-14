import Favard.DualPower17ScalarPacket
import Favard.DualPower17JointBridge
import Favard.CoarseTangent276372.PosSummary
import Favard.CoarseTangent276372.RatioSummary
import Favard.CoarseTangent276372.CoeffSummary
import Favard.CoarseTangent276372.CellSummary
namespace Favard.CoarseTangent276372
open DualRows DualPower17 PackedLanes Set MeasureTheory
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem coarsePositive : ∀ j < 15360, 0 < limb row.ordinates j := by
  intro j hj
  have h : checkRange (fun k => decide (0 < limb row.ordinates k)) 0 15360 = true := by
    decide +kernel
  have e := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  exact of_decide_eq_true (by simpa only [Nat.zero_add] using e)
theorem checked : CorrelatedScalarChecked row 15360 bound low high := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    coarsePositive, by decide +kernel, ?_, by decide +kernel, posAll, ratioAll, coeffAll, cellAll⟩
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> decide +kernel
theorem inverseMoment {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ {z : ℝ | (184320:ℝ)*(3*z) ∈ Icc (276372:ℝ) 276375}, ∀ b : ℕ,
      IntegrableOn (fun x => (frozenTail b z x)⁻¹^(17/8:ℝ)) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail b z x)⁻¹^(17/8:ℝ)) ≤ K*((118901:ℝ)/100000)^b :=
  checked.inverseMoment hε hε'
#print axioms inverseMoment
end Favard.CoarseTangent276372
