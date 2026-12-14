import Favard.DualPower17ScalarPacket
import Favard.DualPower17AffineScalarAssembly
import Favard.CoarseTangent331613.PosSummary
import Favard.CoarseTangent331613.RatioSummary
import Favard.CoarseTangent331613.CoeffSummary
import Favard.CoarseTangent331613.CellSummary
namespace Favard.CoarseTangent331613
open DualRows DualPower17 PackedLanes Set MeasureTheory
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checked : TangentScalarChecked row nodes bound low high := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel, posAll, affineRatioPackets_to_scalar ratioAll, coeffAll, cellAll⟩
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> decide +kernel
theorem inverseMoment {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ {z : ℝ | (221184:ℝ)*(3*z) ∈ Icc (331613:ℝ) 331614}, ∀ b : ℕ,
      IntegrableOn (fun x => (frozenTail b z x)⁻¹^(17/8:ℝ)) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail b z x)⁻¹^(17/8:ℝ)) ≤ K*((118990:ℝ)/100000)^b :=
  checked.inverseMoment hε hε'
#print axioms inverseMoment
end Favard.CoarseTangent331613
