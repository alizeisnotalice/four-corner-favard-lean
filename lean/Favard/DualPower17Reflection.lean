import Favard.DualPower17SpatialBridge
import Favard.DualRowsReflect

/-! Reflect the checked nonnegative half to the signed spatial certificate. -/
noncomputable section
open Set
namespace Favard.DualPower17
open DualRows

private theorem lo_swap (r : Template) (d : Digit) : lo r d.swap = -(hi r d) := by
  have hs (U : ℕ) : delta r U d.swap = -delta r U d := by simp only [delta, Prod.swap]; omega
  simp only [lo,hi,hs]
  rcases le_total (delta r r.A d) (delta r r.B d) with h|h
  · rw [max_eq_right h, min_eq_right (by omega)]
  · rw [max_eq_left h, min_eq_left (by omega)]

private theorem hi_swap (r : Template) (d : Digit) : hi r d.swap = -(lo r d) := by
  have hs (U : ℕ) : delta r U d.swap = -delta r U d := by simp only [delta, Prod.swap]; omega
  simp only [lo,hi,hs]
  rcases le_total (delta r r.A d) (delta r r.B d) with h|h
  · rw [min_eq_left h, max_eq_left (by omega)]
  · rw [min_eq_right h, max_eq_right (by omega)]

theorem coefficientLimb_reflect (low high : ℕ) (e : ℤ) :
    coefficientLimb low high (-e-1) = coefficientLimb low high e := by
  simp only [coefficientLimb, edgeAbs_reflect]

theorem tangentCellSum_reflect (r : Template) (low high : ℕ) (i : ℤ) :
    sum16 (fun d => maxAt (coefficientLimb low high) ((-i-1)-hi r d) (hi r d-lo r d).toNat) =
      sum16 (fun d => maxAt (coefficientLimb low high) (i-hi r d) (hi r d-lo r d).toNat) := by
  conv_lhs => rw [← sum16_swap]
  congr 1
  funext d
  simp only [lo_swap, hi_swap, show -(lo r d) - -(hi r d) = hi r d-lo r d by omega]
  have hh : lo r d ≤ hi r d := (min_le_left ..).trans (le_max_left ..)
  apply maxAt_reflect _ (-1)
  · omega
  · intro e
    rw [show -1-e = -e-1 by omega, coefficientLimb_reflect]

theorem realRow_of_nonnegative_packets {r : Template} {u : ℝ} {bound low high : ℕ}
    (hR : 0 < r.R) (hu : 1 ≤ u ∧ u ≤ 3/2)
    (hg : DualSpatial.Comparable (profile r))
    (hshift : ∀ d : Digit, (r.R:ℝ)*DualSpatial.shift u d ∈ Icc (lo r d:ℝ) (hi r d:ℝ))
    (hratio : ∀ e : ℕ, e < 4*r.R → ratioOK r e = true)
    (hedge : ∀ e : ℕ, e < 4*r.R →
      tangentNumerator unit (ratio r e)*cellWeight r ((e:ℤ)/4) ≤
        (8*unit^3)*coefficientLimb low high e)
    (hcell : ∀ i : ℕ, i < r.R →
      sum16 (fun d => maxAt (coefficientLimb low high) (i-hi r d) (hi r d-lo r d).toNat) ≤
        160*bound*cellWeight r i) :
    DualSpatialReal.Row (17/8) u ((bound:ℝ)/100000) (DualRows.weight r) (profile r) := by
  apply realRow_of_signed_packets hR hu hg hshift
  · intro e h₁ h₂
    by_cases h : 0 ≤ e
    · simpa only [Int.toNat_of_nonneg h] using hratio e.toNat (by omega)
    · let k := (-e-1).toNat
      have he : e = -(k:ℤ)-1 := by dsimp [k]; omega
      have hk : k < 4*r.R := by dsimp [k]; omega
      rw [he,ratioOK_reflect]
      exact hratio k hk
  · intro e h₁ h₂
    by_cases h : 0 ≤ e
    · simpa only [Int.toNat_of_nonneg h] using hedge e.toNat (by omega)
    · let k := (-e-1).toNat
      have he : e = -(k:ℤ)-1 := by dsimp [k]; omega
      have hk : k < 4*r.R := by dsimp [k]; omega
      rw [he, ratio_reflect, coefficientLimb_reflect,
        show (-(k:ℤ)-1)/4 = -((k:ℤ)/4)-1 by omega, cellWeight_reflect]
      exact hedge k hk
  · intro i h₁ h₂
    by_cases h : 0 ≤ i
    · simpa only [Int.toNat_of_nonneg h] using hcell i.toNat (by omega)
    · let k := (-i-1).toNat
      have hi : i = -(k:ℤ)-1 := by dsimp [k]; omega
      have hk : k < r.R := by dsimp [k]; omega
      rw [hi, tangentCellSum_reflect, cellWeight_reflect]
      exact hcell k hk

#print axioms realRow_of_nonnegative_packets
end Favard.DualPower17
