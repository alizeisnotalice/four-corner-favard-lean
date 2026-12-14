import Favard.DualPower17BlockAssembly
import Favard.CoarseTangent42984.PosSummary
import Favard.CoarseTangent42984.RatioSummary
import Favard.CoarseTangent42984.CoeffSummary
import Favard.CoarseTangent42984.CellSummary
namespace Favard.CoarseTangent42984
open DualRows DualPower17 PackedLanes Set MeasureTheory
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checked : TangentChecked row bound low high := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel, posAll, ratioAll, coeffAll, cellAll⟩
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> decide +kernel
theorem inverseMoment {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ {z : ℝ | (28672:ℝ)*(3*z) ∈ Icc (42984:ℝ) 42985}, ∀ b : ℕ,
      IntegrableOn (fun x => (frozenTail b z x)⁻¹^(17/8:ℝ)) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail b z x)⁻¹^(17/8:ℝ)) ≤ K*((119098:ℝ)/100000)^b :=
  checked.inverseMoment hε hε'
#print axioms inverseMoment
end Favard.CoarseTangent42984
