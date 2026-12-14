import Favard.BalancedInverseTransferCompat
import Favard.BalancedInverse21502Compat
import Favard.BalancedInverse21503Compat

/-! Uniform spatial inverse-fifth estimate in one balanced endpoint zone. -/
noncomputable section
open Set MeasureTheory
namespace Favard.BalancedSchedule
open BalancedEndpointInverse

private def innerRows (i : Fin 2) : Template := [cell21502, cell21503][i.val]

private theorem innerRows_checked (i : Fin 2) : Checked (innerRows i) 366947 100000 := by
  fin_cases i
  · exact cell21502_checked
  · exact cell21503_checked

private theorem innerRows_coordinates (i : Fin 2) :
    (innerRows i).R = 14336 ∧ (innerRows i).A = 21502+i.val ∧ (innerRows i).B = 21502+i.val+1 := by
  fin_cases i <;> decide +kernel

theorem balancedSpatialFifthZone1 :
    ∀ r ∈ Ioo (0:ℝ) 1, ∃ H ≥ 0, ∀ s ∈ Icc ((12287:ℝ)/24576) (1/2), ∀ n : ℕ,
      (∫ x in Icc (-1+r) (1-r), (relativeProfile n s x)⁻¹^5) ≤ H*(366947/100000:ℝ)^n :=
  consecutiveRelativeFifth (by decide) (by decide) innerRows innerRows_checked
    innerRows_coordinates (by norm_num) (by norm_num) (by norm_num)

end Favard.BalancedSchedule
