import Favard.DualPower17ScalarPacket
import Favard.DualPower17AffineScalarAssembly
import Favard.CoarseTangent165862.PosSummary
import Favard.CoarseTangent165862.RatioSummary
import Favard.CoarseTangent165862.CoeffSummary
import Favard.CoarseTangent165862.CellSummary
namespace Favard.CoarseTangent165862
open DualRows DualPower17 PackedLanes Set MeasureTheory
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checked : TangentScalarChecked row nodes bound low high := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel, posAll, affineRatioPackets_to_scalar ratioAll, coeffAll, cellAll⟩
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> decide +kernel
theorem inverseMoment {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ {z : ℝ | (110592:ℝ)*(3*z) ∈ Icc (165862:ℝ) 165863}, ∀ b : ℕ,
      IntegrableOn (fun x => (frozenTail b z x)⁻¹^(17/8:ℝ)) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail b z x)⁻¹^(17/8:ℝ)) ≤ K*((119041:ℝ)/100000)^b :=
  checked.inverseMoment hε hε'
#print axioms inverseMoment
end Favard.CoarseTangent165862
