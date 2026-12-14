import Favard.LaggedGeometry
import Favard.LaggedTilt
import Favard.LaggedFlat

/-! Linking the actual delayed flat operator with the vertex certificate. -/
noncomputable section
open Set
namespace Favard

theorem laggedTiltedTransfer_flat (U : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    laggedTiltedTransfer 0 U g x = LaggedSpatial.flatTransfer U g x := by
  have hweight (i j : Fin 3) : laggedFlatWeight i j = (LaggedSpatial.flatWeight i j : ℝ) := by
    fin_cases i <;> fin_cases j <;> norm_num [laggedFlatWeight,LaggedSpatial.flatWeight]
  unfold laggedTiltedTransfer LaggedSpatial.flatTransfer LaggedSpatial.flatNumerator
  simp_rw [laggedTiltProb_zero, laggedFlatProb, transferStep, hweight]
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem laggedU_mem_flat_walls {t : ℝ} (ht : t ∈ Icc (14809/19751:ℝ) (118511/157969)) :
    laggedU t ∈ Icc (2879/3840:ℝ) (2881/3840) := by
  obtain ⟨hl, hu⟩ := laggedU_mem_first_gap ht
  exact ⟨by linarith only [hl], by linarith only [hu]⟩

end Favard
