import Favard.CorrelatedDualRow
import Favard.DualRowsReflect

/-! The finite tests use one coarse profile and one weight on all parameter
panels. Each panel bounds the joint denominator at its own vertices. -/
namespace Favard.DualCorrelated

open DualRows (Template limb unit ratio cellWeight upper sum16 checkRange checkedBlocks)

def edgeOK (r : Template) (M : ℕ) (e : ℤ) : Bool :=
  decide (0 < ratio r e) &&
  (List.range (2*(r.B-r.A)+1)).all fun j =>
    let Y : ℤ := 2*(r.A:ℤ)+j
    let C := 2*unit
    let w := coarseKnots r M
    let v := ratio r e
    decide (C*integerSpline (4*r.D) w e ≤ v*fastIntegerDenominator r.D M w e Y ∧
      C*integerSpline (4*r.D) w (e+1) ≤ v*fastIntegerDenominator r.D M w (e+1) Y)

def cellOK (r : Template) (a b : ℕ) (i : ℤ) : Bool :=
  decide (b*sum16 (upper r i) ≤ a*16*unit^3*cellWeight r i)

private theorem edgeOK_sound (r : Template) (M : ℕ) (e : ℤ) (hab : r.A ≤ r.B)
    (h : edgeOK r M e = true) :
    0 < ratio r e ∧ ∀ X : ℤ, X=e ∨ X=e+1 → ∀ Y : ℤ, 2*(r.A:ℤ) ≤ Y → Y ≤ 2*(r.B:ℤ) →
      2*unit*integerSpline (4*r.D) (coarseKnots r M) X ≤
        ratio r e*integerDenominator r.D M (coarseKnots r M) X Y := by
  unfold edgeOK at h
  rw [Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1, ?_⟩
  intro X hX Y hY₀ hY₁
  let j := (Y-2*(r.A:ℤ)).toNat
  have hj : j < 2*(r.B-r.A)+1 := by omega
  have hY : 2*(r.A:ℤ)+j = Y := by omega
  have hcmp := of_decide_eq_true (List.all_eq_true.mp h.2 j (List.mem_range.mpr hj))
  rcases hX with rfl|rfl
  · simpa only [hY,fastIntegerDenominator_eq] using hcmp.1
  · simpa only [hY,fastIntegerDenominator_eq] using hcmp.2

private theorem cellOK_reflect (r : Template) (a b : ℕ) (i : ℤ) :
    cellOK r a b (-i-1) = cellOK r a b i := by
  have h : sum16 (upper r (-i-1)) = sum16 (upper r i) := by
    rw [← DualRows.sum16_swap (upper r (-i-1))]
    simp only [DualRows.upper_reflect]
  simp only [cellOK,h,DualRows.cellWeight_reflect]

private theorem edge_reflect (r : Template) (M : ℕ) (e : ℤ) (hD : 0 < r.D)
    (he : 0 < ratio r (-e-1) ∧
      ∀ X : ℤ, X=(-e-1) ∨ X=(-e-1)+1 → ∀ Y : ℤ, 2*(r.A:ℤ) ≤ Y → Y ≤ 2*(r.B:ℤ) →
        2*unit*integerSpline (4*r.D) (coarseKnots r M) X ≤
         ratio r (-e-1)*integerDenominator r.D M (coarseKnots r M) X Y) :
    0 < ratio r e ∧ ∀ X : ℤ, X=e ∨ X=e+1 → ∀ Y : ℤ, 2*(r.A:ℤ) ≤ Y → Y ≤ 2*(r.B:ℤ) →
      2*unit*integerSpline (4*r.D) (coarseKnots r M) X ≤
        ratio r e*integerDenominator r.D M (coarseKnots r M) X Y := by
  refine ⟨by simpa only [DualRows.ratio_reflect] using he.1, ?_⟩
  intro X hX Y hY₀ hY₁
  have hW (k : ℤ) : coarseKnots r M (-k) = coarseKnots r M k := by simp [coarseKnots]
  have hX' : -X=(-e-1) ∨ -X=(-e-1)+1 := by omega
  simpa only [DualRows.ratio_reflect,integerSpline_even (by omega : 0 < 4*r.D) _ hW,
    integerDenominator_even hD _ _ hW] using he.2 (-X) hX' Y hY₀ hY₁

/-- A positive-edge replay suffices, because the signed floor reflects by
`e ↦ -e-1` and the lattice knots reflect by `X ↦ -X`. -/
theorem checked_of_blocks (r : Template) (M a b : ℕ) (hsize : r.R = r.D*M ∧ 0 < r.D ∧
    (12:ℤ) ∣ (r.D:ℤ) ∧ 0 < M) (h32 : r.R%32=0) (hband : r.R ≤ r.A ∧ r.A < r.B ∧ 2*r.B ≤ 3*r.R)
    (hρ : 0 < b) (hp : checkRange (fun k => decide (0 < limb r.ordinates k)) 0 M = true)
    (he : checkedBlocks (fun k => edgeOK r M k) (4*r.R/32))
    (hc : checkedBlocks (fun k => cellOK r a b k) (r.R/32)) :
    Checked r M a b := by
  refine ⟨hsize,hband,?_,?_,hρ,?_⟩
  · intro k hk
    exact of_decide_eq_true (by simpa [checkRange] using
      (List.all_eq_true.mp hp k (List.mem_range.mpr hk)))
  · intro e hlo hhi
    have pos (j : ℤ) (hj : 0 ≤ j) (hj' : j < 4*(r.R:ℤ)) : edgeOK r M j = true := by
      have hh := DualRows.checkedBlocks_at he (k := j.toNat) (by omega)
      simpa only [Int.toNat_of_nonneg hj] using hh
    by_cases he' : 0 ≤ e
    · exact edgeOK_sound r M e hband.2.1.le (pos e he' hhi)
    · exact edge_reflect r M e hsize.2.1
        (edgeOK_sound r M (-e-1) hband.2.1.le (pos (-e-1) (by omega) (by omega)))
  · intro i hlo hhi
    have pos (j : ℤ) (hj : 0 ≤ j) (hj' : j < (r.R:ℤ)) : cellOK r a b j = true := by
      have hh := DualRows.checkedBlocks_at hc (k := j.toNat) (by omega)
      simpa only [Int.toNat_of_nonneg hj] using hh
    by_cases hi : 0 ≤ i
    · exact of_decide_eq_true (pos i hi hhi)
    · have hneg : cellOK r a b i = true := by
        simpa only [cellOK_reflect] using pos (-i-1) (by omega) (by omega)
      exact of_decide_eq_true hneg

end Favard.DualCorrelated
