import Favard.BalancedInverseTransferCompat
import Favard.BalancedInverse122863ShardsCompat
import Favard.BalancedInverse122864ShardsCompat
import Favard.BalancedInverse73719ShardsCompat
import Favard.BalancedInverse73720ShardsCompat
import Favard.BalancedInverse73721ShardsCompat

/-! Uniform spatial inverse-fifth estimate in the outer balanced endpoint zone. -/
noncomputable section
open Set MeasureTheory
namespace Favard.BalancedSchedule
open BalancedEndpointInverse

private def lowerRows (i : Fin 2) : Template := [cell122863, cell122864][i.val]

private theorem lowerRows_checked (i : Fin 2) : Checked (lowerRows i) 265930 100000 := by
  fin_cases i
  · exact cell122863_checked
  · exact cell122864_checked

private theorem lowerRows_coordinates (i : Fin 2) :
    (lowerRows i).R = 81920 ∧ (lowerRows i).A = 122863+i.val ∧ (lowerRows i).B = 122863+i.val+1 := by
  fin_cases i <;> decide +kernel

private def upperRows (i : Fin 3) : Template := [cell73719, cell73720, cell73721][i.val]

private theorem upperRows_checked (i : Fin 3) : Checked (upperRows i) 265930 100000 := by
  fin_cases i
  · exact cell73719_checked
  · exact cell73720_checked
  · exact cell73721_checked

private theorem upperRows_coordinates (i : Fin 3) :
    (upperRows i).R = 49152 ∧ (upperRows i).A = 73719+i.val ∧ (upperRows i).B = 73719+i.val+1 := by
  fin_cases i <;> decide +kernel

private theorem lowerPart :
    ∀ r ∈ Ioo (0:ℝ) 1, ∃ H ≥ 0, ∀ s ∈ Icc ((138221:ℝ)/276480) (122865/245760), ∀ n : ℕ,
      (∫ x in Icc (-1+r) (1-r), (relativeProfile n s x)⁻¹^5) ≤ H*(265930/100000:ℝ)^n :=
  consecutiveRelativeFifth (by decide) (by decide) lowerRows lowerRows_checked
    lowerRows_coordinates (by norm_num) (by norm_num) (by norm_num)

private theorem upperPart :
    ∀ r ∈ Ioo (0:ℝ) 1, ∃ H ≥ 0, ∀ s ∈ Icc ((122865:ℝ)/245760) (12287/24576), ∀ n : ℕ,
      (∫ x in Icc (-1+r) (1-r), (relativeProfile n s x)⁻¹^5) ≤ H*(265930/100000:ℝ)^n :=
  consecutiveRelativeFifth (by decide) (by decide) upperRows upperRows_checked
    upperRows_coordinates (by norm_num) (by norm_num) (by norm_num)

theorem balancedSpatialFifthZone2 :
    ∀ r ∈ Ioo (0:ℝ) 1, ∃ H ≥ 0, ∀ s ∈ Icc ((138221:ℝ)/276480) (12287/24576), ∀ n : ℕ,
      (∫ x in Icc (-1+r) (1-r), (relativeProfile n s x)⁻¹^5) ≤ H*(265930/100000:ℝ)^n := by
  intro r hr
  obtain ⟨L,hL,hLower⟩ := lowerPart r hr
  obtain ⟨U,_,hUpper⟩ := upperPart r hr
  refine ⟨max L U, hL.trans (le_max_left L U), fun s hs n => ?_⟩
  rcases le_total s (122865/245760:ℝ) with h | h
  · exact (hLower s ⟨hs.1,h⟩ n).trans (mul_le_mul_of_nonneg_right (le_max_left L U) (by positivity))
  · exact (hUpper s ⟨h,hs.2⟩ n).trans (mul_le_mul_of_nonneg_right (le_max_right L U) (by positivity))

end Favard.BalancedSchedule
