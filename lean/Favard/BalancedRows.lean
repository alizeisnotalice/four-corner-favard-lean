import Favard.BalancedFlatKernel
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Exact signed-cell enclosure for the balanced flat law. The certificate
rows use the common weight denominator 40 and the transfer factor 4. -/

namespace Favard.BalancedRows

open Set MeasureTheory Filter
open scoped BigOperators

noncomputable def shift (δ : ℝ) (d : Digit) : ℝ :=
  (digitValue d.1 : ℝ) * (3/2-δ) + (digitValue d.2 : ℝ) * (3/2+δ)

noncomputable def flatOperator (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∑ d : Digit, (digitWeight d : ℝ) * f (4*x + shift δ d)) / 10

private theorem digitValue_rev (i : Fin 3) : digitValue (Fin.rev i) = -digitValue i := by
  fin_cases i <;> decide

private theorem digitWeight_rev (d : Digit) :
    digitWeight (Fin.rev d.1, Fin.rev d.2) = digitWeight d := by
  rcases d with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> decide

theorem flatOperator_even {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) (δ x : ℝ) :
    flatOperator δ f (-x) = flatOperator δ f x := by
  unfold flatOperator
  congr 1
  apply Fintype.sum_equiv ((Fin.revPerm : Equiv.Perm (Fin 3)).prodCongr Fin.revPerm)
  intro d
  change (digitWeight d : ℝ) * f (4 * -x + shift δ d) =
    (digitWeight (Fin.rev d.1, Fin.rev d.2) : ℝ) * f (4*x + shift δ (Fin.rev d.1, Fin.rev d.2))
  rw [digitWeight_rev]
  congr 1
  rw [show 4 * -x + shift δ d = -(4*x + shift δ (Fin.rev d.1, Fin.rev d.2)) by
    simp only [shift, digitValue_rev, Int.cast_neg]; ring, hf]

/-- Even step vector, interpreted as zero at and beyond either endpoint. -/
noncomputable def stepProfile (R : ℕ) (v : ℕ → ℕ) (x : ℝ) : ℝ :=
  (cell R v ⌊(R:ℝ)*|x|⌋.toNat : ℝ)

theorem stepProfile_even (R : ℕ) (v : ℕ → ℕ) (x : ℝ) :
    stepProfile R v (-x) = stepProfile R v x := by rw [stepProfile, abs_neg, stepProfile]

theorem stepProfile_nonneg (R : ℕ) (v : ℕ → ℕ) (x : ℝ) :
    0 ≤ stepProfile R v x := Nat.cast_nonneg _

theorem stepProfile_zero {R : ℕ} (v : ℕ → ℕ) {x : ℝ} (hx : 1 ≤ |x|) :
    stepProfile R v x = 0 := by
  have h : (R : ℤ) ≤ ⌊(R:ℝ)*|x|⌋ := Int.le_floor.mpr (by
    push_cast; exact le_mul_of_one_le_right (Nat.cast_nonneg R) hx)
  have h' : R ≤ ⌊(R:ℝ)*|x|⌋.toNat := by omega
  simp [stepProfile, cell, not_lt.mpr h']

theorem stepProfile_cast_edge (R : ℕ) (v : ℕ → ℕ) {y : ℝ}
    (h : ((⌊(R:ℝ)*y⌋ : ℤ) : ℝ) < R*y) :
    stepProfile R v y = (edge R v ⌊(R:ℝ)*y⌋ : ℝ) := by
  by_cases hy : 0 ≤ y
  · have hk : 0 ≤ ⌊(R:ℝ)*y⌋ := Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) hy)
    simp [stepProfile, edge, edgeIndex, abs_of_nonneg hy, hk]
  · have hf : ⌊(R:ℝ)*|y|⌋ = -1 - ⌊(R:ℝ)*y⌋ := by
      apply Int.floor_eq_iff.mpr
      have hl := Int.lt_floor_add_one ((R:ℝ)*y)
      rw [abs_of_neg (lt_of_not_ge hy), mul_neg]
      push_cast
      constructor <;> linarith only [h,hl]
    have hk : ⌊(R:ℝ)*y⌋ < 0 := by
      apply Int.floor_lt.mpr
      have hR : 0 < R := by
        by_contra! hR
        have hz : R = 0 := by omega
        simp [hz] at h
      simpa using mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hR : (0:ℝ) < R) (lt_of_not_ge hy)
    simp [stepProfile, edge, edgeIndex, hf, not_le.mpr hk]

theorem shift_mem_box (r : Row) (hR : r.R % 2 = 0) {δ : ℝ}
    (hδ : (r.a:ℝ) ≤ r.R*δ ∧ (r.R:ℝ)*δ ≤ r.b) (d : Digit) :
    (boxLeft r d : ℝ) ≤ r.R * shift δ d ∧ (r.R:ℝ) * shift δ d ≤ boxRight r d := by
  let c := digitValue d.2 - digitValue d.1
  have hscale : ((r.R:ℝ) / 2) = ((r.R / 2 : ℕ) : ℝ) := by
    have h : r.R = 2 * (r.R / 2) := by omega
    have h' : (r.R:ℝ) = 2*((r.R / 2:ℕ):ℝ) := by exact_mod_cast h
    linarith
  have hformula : (r.R:ℝ) * shift δ d =
    3 * ((r.R / 2:ℕ):ℝ) * ((digitValue d.1:ℝ) + digitValue d.2) + (c:ℝ) * (r.R*δ) := by
    rw [← hscale]
    unfold shift
    dsimp [c]
    push_cast
    ring
  rw [hformula]
  simp only [boxLeft, boxRight, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
    Int.cast_min, Int.cast_max]
  change _ + min _ _ ≤ _ + (c:ℝ) * (r.R*δ) ∧ _ + (c:ℝ) * (r.R*δ) ≤ _ + max _ _
  rcases le_total 0 (c:ℝ) with hc|hc
  · exact ⟨add_le_add_right ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left hδ.1 hc)) _,
      add_le_add_right ((mul_le_mul_of_nonneg_left hδ.2 hc).trans (le_max_right _ _)) _⟩
  · exact ⟨add_le_add_right ((min_le_right _ _).trans (mul_le_mul_of_nonpos_left hδ.2 hc)) _,
      add_le_add_right ((mul_le_mul_of_nonpos_left hδ.1 hc).trans (le_max_left _ _)) _⟩

theorem target_edge_mem (r : Row) (hR : r.R % 2 = 0) {δ x : ℝ}
    (hδ : (r.a:ℝ) ≤ r.R*δ ∧ (r.R:ℝ)*δ ≤ r.b) {j : ℕ}
    (hx : (j:ℝ) ≤ r.R*x ∧ (r.R:ℝ)*x < (j:ℝ)+1) (d : Digit) :
    let k := ⌊(r.R:ℝ)*(4*x+shift δ d)⌋
    4*(j:ℤ)+boxLeft r d ≤ k ∧ k ≤ 4*(j:ℤ)+boxRight r d+3 := by
  dsimp
  have h := shift_mem_box r hR hδ d
  constructor
  · apply Int.le_floor.mpr
    push_cast
    nlinarith only [h.1,hx.1]
  · apply Int.lt_add_one_iff.mp
    apply Int.floor_lt.mpr
    push_cast
    nlinarith only [h.2,hx.2]

private theorem minAt_le (v : ℤ → ℕ) (i : ℤ) {k n : ℕ} (hk : k ≤ n) :
    minAt v i n ≤ v (i+k) := by
  induction n with
  | zero => simp_all [minAt]
  | succ n ih =>
    rcases lt_or_eq_of_le hk with h|rfl
    · exact (min_le_left _ _).trans (ih (by omega))
    · exact min_le_right _ _

private theorem le_maxAt (v : ℤ → ℕ) (i : ℤ) {k n : ℕ} (hk : k ≤ n) :
    v (i+k) ≤ maxAt v i n := by
  induction n with
  | zero => simp_all [maxAt]
  | succ n ih =>
    rcases lt_or_eq_of_le hk with h|rfl
    · exact (ih (by omega)).trans (le_max_left _ _)
    · exact le_max_right _ _

theorem lower_le_edge (r : Row) (v : ℕ → ℕ) (j : ℕ) (d : Digit) {k : ℤ}
    (h₁ : 4*(j:ℤ)+boxLeft r d ≤ k) (h₂ : k ≤ 4*(j:ℤ)+boxRight r d+3) :
    lowerAt r v j d ≤ edge r.R v k := by
  have h := minAt_le (edge r.R v) (4*(j:ℤ)+boxLeft r d)
    (k := (k-(4*(j:ℤ)+boxLeft r d)).toNat) (n := (boxRight r d + 3 - boxLeft r d).toNat) (by omega)
  simpa only [lowerAt, show 4*(j:ℤ)+boxLeft r d+((k-(4*(j:ℤ)+boxLeft r d)).toNat:ℤ) = k by omega] using h

theorem edge_le_upper (r : Row) (v : ℕ → ℕ) (j : ℕ) (d : Digit) {k : ℤ}
    (h₁ : 4*(j:ℤ)+boxLeft r d ≤ k) (h₂ : k ≤ 4*(j:ℤ)+boxRight r d+3) :
    edge r.R v k ≤ upperAt r v j d := by
  have h := le_maxAt (edge r.R v) (4*(j:ℤ)+boxLeft r d)
    (k := (k-(4*(j:ℤ)+boxLeft r d)).toNat) (n := (boxRight r d + 3 - boxLeft r d).toNat) (by omega)
  simpa only [upperAt, show 4*(j:ℤ)+boxLeft r d+((k-(4*(j:ℤ)+boxLeft r d)).toNat:ℤ) = k by omega] using h

theorem digitList_sum {A : Type*} [AddCommMonoid A] (f : Digit → A) :
    (digitList.map f).sum = ∑ d : Digit, f d := by
  rw [Fintype.sum_prod_type]
  simp only [digitList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.sum_univ_succ,
    Finset.sum_fin_eq_sum_range]
  simp [add_assoc]

theorem envelope_at_cell (r : Row) (v : ℕ → ℕ) (hR : r.R % 2 = 0) {δ x : ℝ}
    (hδ : (r.a:ℝ) ≤ r.R*δ ∧ (r.R:ℝ)*δ ≤ r.b) {j : ℕ}
    (hx : (j:ℝ) ≤ r.R*x ∧ (r.R:ℝ)*x < (j:ℝ)+1)
    (hne : ∀ d : Digit, ((⌊(r.R:ℝ)*(4*x+shift δ d)⌋ : ℤ) : ℝ) < r.R*(4*x+shift δ d)) :
    (lowerNum r v j : ℝ) / 10 ≤ flatOperator δ (stepProfile r.R v) x ∧
      flatOperator δ (stepProfile r.R v) x ≤ (upperNum r v j : ℝ) / 10 := by
  unfold lowerNum upperNum flatOperator
  rw [digitList_sum, digitList_sum]
  push_cast
  constructor <;> apply (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 10)).mpr <;>
    apply Finset.sum_le_sum <;> intro d hd
  · rw [stepProfile_cast_edge _ _ (hne d)]
    have hk := target_edge_mem r hR hδ hx d
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast lower_le_edge r v j d hk.1 hk.2) (by positivity)
  · rw [stepProfile_cast_edge _ _ (hne d)]
    have hk := target_edge_mem r hR hδ hx d
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast edge_le_upper r v j d hk.1 hk.2) (by positivity)

/-- The fixed-parameter exceptional set is a finite union of countable
affine preimages of the integer grid. -/
theorem ae_off_grid (r : Row) (hR : 0 < r.R) (δ σ : ℝ) (hσ : σ ≠ 0) :
    ∀ᵐ x : ℝ, ∀ d : Digit,
      ((⌊(r.R:ℝ)*(4*(σ*x)+shift δ d)⌋ : ℤ) : ℝ) < r.R*(4*(σ*x)+shift δ d) := by
  apply Filter.eventually_all.mpr
  intro d
  let F (x : ℝ) := (r.R:ℝ)*(4*(σ*x)+shift δ d)
  have hR' : 0 < (r.R:ℝ) := by exact_mod_cast hR
  have hinj : Function.Injective F := by
    intro x y h
    dsimp [F] at h
    have hh := mul_left_cancel₀ (ne_of_gt hR') h
    have hs : σ*x = σ*y := by linarith only [hh]
    exact mul_left_cancel₀ hσ hs
  have hct := (Set.countable_range (fun k : ℤ => (k : ℝ))).preimage hinj
  apply ae_iff.mpr
  refine measure_mono_null (fun x hx => ?_) (hct.measure_zero volume)
  refine ⟨⌊F x⌋, ?_⟩
  exact le_antisymm (Int.floor_le _) (le_of_not_gt hx)

theorem shift_abs_le {δ : ℝ} (hdlo : -(3/2:ℝ) ≤ δ) (hdhi : δ ≤ 3/2) (d : Digit) :
    |shift δ d| ≤ 3 := by
  rcases d with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> apply abs_le.mpr <;>
    norm_num [shift, digitValue] <;> constructor <;> linarith

theorem flatOperator_outside {δ x : ℝ} {f : ℝ → ℝ}
    (hdlo : -(3/2:ℝ) ≤ δ) (hdhi : δ ≤ 3/2) (hx : 1 ≤ |x|)
    (hf : ∀ y, 1 ≤ |y| → f y = 0) : flatOperator δ f x = 0 := by
  have hzero (d : Digit) : f (4*x+shift δ d) = 0 := by
    apply hf
    have hs := shift_abs_le hdlo hdhi d
    have ht := abs_add_le (4*x+shift δ d) (-shift δ d)
    rw [add_neg_cancel_right, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)] at ht
    linarith only [ht,hs,hx]
  simp [flatOperator,hzero]

private theorem envelope_checked_at (r : Row) (lo hi : ℕ → ℕ) (hR : 0 < r.R)
    (hEven : r.R % 2 = 0) (hpp : r.ppm ≤ 1000000)
    (hlo : LowerChecked r lo) (hhi : UpperChecked r hi) {δ x : ℝ}
    (hδ : (r.a:ℝ) ≤ r.R*δ ∧ (r.R:ℝ)*δ ≤ r.b)
    (hδlo : -(3/2:ℝ) ≤ δ) (hδhi : δ ≤ 3/2)
    (hx : 0 ≤ x)
    (hne : ∀ d : Digit, ((⌊(r.R:ℝ)*(4*x+shift δ d)⌋ : ℤ) : ℝ) < r.R*(4*x+shift δ d)) :
    (1-(r.ppm:ℝ)/1000000)*stepProfile r.R lo x ≤ flatOperator δ (stepProfile r.R lo) x ∧
      flatOperator δ (stepProfile r.R hi) x ≤ (1+(r.ppm:ℝ)/1000000)*stepProfile r.R hi x := by
  by_cases hx1 : 1 ≤ x
  · rw [stepProfile_zero _ ((le_abs_self x).trans' hx1), stepProfile_zero _ ((le_abs_self x).trans' hx1),
      flatOperator_outside hδlo hδhi ((le_abs_self x).trans' hx1) (fun _ => stepProfile_zero _),
      flatOperator_outside hδlo hδhi ((le_abs_self x).trans' hx1) (fun _ => stepProfile_zero _)]
    simp
  let j := ⌊(r.R:ℝ)*x⌋.toNat
  have hR' : 0 < (r.R:ℝ) := by exact_mod_cast hR
  have hjk : 0 ≤ ⌊(r.R:ℝ)*x⌋ := Int.floor_nonneg.mpr (mul_nonneg hR'.le hx)
  have hj : (j:ℤ) = ⌊(r.R:ℝ)*x⌋ := Int.toNat_of_nonneg hjk
  have hj' : (j:ℝ) = (⌊(r.R:ℝ)*x⌋:ℤ) := by exact_mod_cast hj
  have hcell : (j:ℝ) ≤ r.R*x ∧ (r.R:ℝ)*x < (j:ℝ)+1 := by
    rw [hj']; exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hjR : j < r.R := by
    exact_mod_cast (hcell.1.trans_lt (mul_lt_of_lt_one_right hR' (lt_of_not_ge hx1)))
  have hvalue (v : ℕ → ℕ) : stepProfile r.R v x = v j := by
    unfold stepProfile
    rw [abs_of_nonneg hx]
    change (cell r.R v j : ℝ) = _
    simp [cell, hjR]
  have hin := (envelope_at_cell r lo hEven hδ hcell hne).1
  have hout := (envelope_at_cell r hi hEven hδ hcell hne).2
  have hnl : (10*(1000000-r.ppm)*lo j : ℕ) ≤ 1000000*lowerNum r lo j := (hlo.2 j hjR).2
  have hnu : (1000000*upperNum r hi j : ℕ) ≤ 10*(1000000+r.ppm)*hi j := (hhi j hjR).2
  have hnl' : (10:ℝ)*(1000000-r.ppm)*lo j ≤ 1000000*lowerNum r lo j := by
    have hnlcast : (((10*(1000000-r.ppm)*lo j : ℕ):ℝ)) ≤ ((1000000*lowerNum r lo j : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnl
    simpa only [Nat.cast_mul, Nat.cast_sub hpp, Nat.cast_ofNat] using hnlcast
  have hnu' : (1000000:ℝ)*upperNum r hi j ≤ 10*(1000000+r.ppm)*hi j := by exact_mod_cast hnu
  rw [hvalue, hvalue]
  constructor
  · exact (by linarith only [hnl'] :
      (1-(r.ppm:ℝ)/1000000)*(lo j:ℝ) ≤ (lowerNum r lo j:ℝ)/10).trans hin
  · exact hout.trans (by linarith only [hnu'])

/-- Soundness of the arithmetic comparisons for the actual real-valued operator. -/
theorem checked_ae (r : Row) (lo hi : ℕ → ℕ) (hR : 0 < r.R)
    (hEven : r.R % 2 = 0) (hpp : r.ppm ≤ 1000000)
    (hlo : LowerChecked r lo) (hhi : UpperChecked r hi) {δ : ℝ}
    (hδ : (r.a:ℝ) ≤ r.R*δ ∧ (r.R:ℝ)*δ ≤ r.b)
    (hδlo : -(3/2:ℝ) ≤ δ) (hδhi : δ ≤ 3/2) :
    ∀ᵐ x : ℝ, (1-(r.ppm:ℝ)/1000000)*stepProfile r.R lo x ≤ flatOperator δ (stepProfile r.R lo) x ∧
      flatOperator δ (stepProfile r.R hi) x ≤ (1+(r.ppm:ℝ)/1000000)*stepProfile r.R hi x := by
  filter_upwards [ae_off_grid r hR δ 1 one_ne_zero,
    ae_off_grid r hR δ (-1) (by norm_num)] with x hpos hneg
  by_cases hx : 0 ≤ x
  · exact envelope_checked_at r lo hi hR hEven hpp hlo hhi hδ hδlo hδhi hx (by simpa using hpos)
  · have h := envelope_checked_at r lo hi hR hEven hpp hlo hhi hδ hδlo hδhi
        (show 0 ≤ -x by linarith) (by simpa using hneg)
    simpa only [stepProfile_even, flatOperator_even (stepProfile_even _ _)] using h

end Favard.BalancedRows
