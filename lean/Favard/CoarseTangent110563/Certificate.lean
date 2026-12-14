import Favard.DualPower17ScalarPacket
import Favard.DualPower17AffineScalarAssembly
import Favard.CoarseTangent110563.PosSummary
import Favard.CoarseTangent110563.RatioSummary
import Favard.CoarseTangent110563.CoeffSummary
import Favard.CoarseTangent110563.CellSummary
namespace Favard.CoarseTangent110563
open DualRows DualPower17 PackedLanes Set MeasureTheory
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checked : TangentScalarChecked row nodes bound low high := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel, posAll, affineRatioPackets_to_scalar ratioAll, coeffAll, cellAll⟩
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> decide +kernel
theorem inverseMoment {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ {z : ℝ | (73728:ℝ)*(3*z) ∈ Icc (110563:ℝ) 110564}, ∀ b : ℕ,
      IntegrableOn (fun x => (frozenTail b z x)⁻¹^(17/8:ℝ)) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail b z x)⁻¹^(17/8:ℝ)) ≤ K*((118708:ℝ)/100000)^b :=
  checked.inverseMoment hε hε'
#print axioms inverseMoment
end Favard.CoarseTangent110563
