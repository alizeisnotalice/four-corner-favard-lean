import Favard.Basic
import Mathlib.Data.Int.Interval

/-! Finite difference-prefix estimates in angle-density (4)–(5). At each
digit the two equal binary choices give difference zero with multiplicity
two. The left and right differences each have multiplicity one. -/
noncomputable section
open Finset
namespace Favard

/-- The last factor is the least significant base-four digit. -/
def DiffWord : ℕ → Type
  | 0 => Unit
  | j+1 => DiffWord j × Fin 3

instance diffWordFintype : (j : ℕ) → Fintype (DiffWord j)
  | 0 => inferInstanceAs (Fintype Unit)
  | j+1 => @instFintypeProd _ _ (diffWordFintype j) inferInstance

instance diffWordDecidableEq : (j : ℕ) → DecidableEq (DiffWord j)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | j+1 => @instDecidableEqProd _ _ (diffWordDecidableEq j) inferInstance

def diffPrefixCode : (j : ℕ) → DiffWord j → ℤ
  | 0, _ => 0
  | j+1, (w,d) => 4 * diffPrefixCode j w + (d.val : ℤ) - 1

def diffPrefixCenter (j : ℕ) (w : DiffWord j) : ℝ :=
  3 * (4:ℝ)⁻¹ ^ j * (diffPrefixCode j w : ℝ)

def diffDigitWeight (d : Fin 3) : ℝ := if d = 1 then 1/2 else 1/4

def diffPrefixWeight : (j : ℕ) → DiffWord j → ℝ
  | 0, _ => 1
  | j+1, (w,d) => diffPrefixWeight j w * diffDigitWeight d

theorem diffPrefixCode_injective (j : ℕ) : Function.Injective (diffPrefixCode j) := by
  induction j with
  | zero => rintro ⟨⟩ ⟨⟩ _; rfl
  | succ j ih =>
    rintro ⟨w,d⟩ ⟨v,c⟩ he
    change 4 * diffPrefixCode j w + (d.val : ℤ) - 1 =
      4 * diffPrefixCode j v + (c.val : ℤ) - 1 at he
    have hcode : diffPrefixCode j w = diffPrefixCode j v := by omega
    have hd : d = c := Fin.ext (by omega)
    rw [ih hcode, hd]

theorem diffPrefixCenter_gap (j : ℕ) {w v : DiffWord j} (hne : w ≠ v) :
    3 * (4:ℝ)⁻¹ ^ j ≤ |diffPrefixCenter j w - diffPrefixCenter j v| := by
  have hcode := (diffPrefixCode_injective j).ne hne
  have h : (1:ℤ) ≤ |diffPrefixCode j w - diffPrefixCode j v| := by
    rcases lt_or_gt_of_ne hcode with h | h
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  have hc : (1:ℝ) ≤ |(diffPrefixCode j w : ℝ) - (diffPrefixCode j v : ℝ)| := by exact_mod_cast h
  unfold diffPrefixCenter
  rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ 3*(4:ℝ)⁻¹^j by positivity)]
  simpa using mul_le_mul_of_nonneg_left hc (show 0 ≤ 3*(4:ℝ)⁻¹^j by positivity)

theorem diffPrefixWeight_nonneg (j : ℕ) (w : DiffWord j) : 0 ≤ diffPrefixWeight j w := by
  induction j with
  | zero => exact zero_le_one
  | succ j ih =>
    exact mul_nonneg (ih w.1) (by unfold diffDigitWeight; split <;> norm_num)

theorem diffPrefixWeight_sum (j : ℕ) : ∑ w, diffPrefixWeight j w = 1 := by
  induction j with
  | zero => change (∑ _ : Unit, (1:ℝ)) = 1; simp
  | succ j ih =>
    change (∑ w : DiffWord j × Fin 3, diffPrefixWeight j w.1 * diffDigitWeight w.2) = 1
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum]
    have hw : (∑ d : Fin 3, diffDigitWeight d) = 1 := by norm_num [Fin.sum_univ_succ, diffDigitWeight]
    simpa only [hw, mul_one] using ih

theorem diffPrefixWeight_sq_sum (j : ℕ) :
    ∑ w, (diffPrefixWeight j w)^2 = (3/8:ℝ)^j := by
  induction j with
  | zero => change (∑ _ : Unit, (1:ℝ)^2) = (3/8)^0; simp
  | succ j ih =>
    change (∑ w : DiffWord j × Fin 3, (diffPrefixWeight j w.1 * diffDigitWeight w.2)^2) = _
    rw [Fintype.sum_prod_type]
    simp_rw [mul_pow, ← mul_sum]
    have hw : (∑ d : Fin 3, (diffDigitWeight d)^2) = 3/8 := by
      norm_num [Fin.sum_univ_succ, diffDigitWeight]
    rw [hw, ← sum_mul, ih, pow_succ]

/-- Count centers in a closed strip, including both possible boundary hits. -/
theorem diffPrefix_strip_card (j : ℕ) (x B : ℝ) (hB : 0 ≤ B) :
    (univ.filter (fun w : DiffWord j =>
      diffPrefixCenter j w ∈ Set.Icc x (x + B * (4:ℝ)⁻¹^j))).card ≤ ⌊B/3⌋₊ + 1 := by
  classical
  let scale := 3*(4:ℝ)⁻¹^j
  have hs : 0 < scale := by dsimp [scale]; positivity
  let y := x/scale
  let z := y + B/3
  have hcode (w : DiffWord j) (hw : diffPrefixCenter j w ∈ Set.Icc x (x+B*(4:ℝ)⁻¹^j)) :
      diffPrefixCode j w ∈ Icc ⌈y⌉ ⌊z⌋ := by
    refine mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩
    · exact (div_le_iff₀ hs).mpr (by simpa [scale, diffPrefixCenter, mul_comm] using hw.1)
    · apply (mul_le_mul_iff_left₀ hs).mp
      have hy : y*scale = x := div_mul_cancel₀ _ hs.ne'
      dsimp only [z]
      rw [add_mul, hy]
      have he : B/3*scale = B*(4:ℝ)⁻¹^j := by dsimp [scale]; ring
      rw [he, mul_comm]
      exact hw.2
  refine (card_le_card_of_injOn (diffPrefixCode j) (fun w hw => hcode w (mem_filter.mp hw).2)
    (diffPrefixCode_injective j).injOn).trans ?_
  rw [Int.card_Icc]
  have hdiff : ⌊z⌋ - ⌈y⌉ ≤ ⌊B/3⌋ := by
    apply Int.le_floor.mpr
    push_cast
    have hz := Int.floor_le z
    dsimp only [z] at hz
    linarith only [hz, Int.le_ceil y]
  have hn : (⌊B/3⌋₊ : ℤ) = ⌊B/3⌋ := Int.natCast_floor_eq_floor (by positivity)
  omega

/-- Regroup the four equally likely ordered bit pairs according to their signed
difference, labeling the differences -1, 0, 1 by 0, 1, 2, respectively. -/
def diffDigitOfPair (a b : Fin 2) : Fin 3 := ⟨a.val+1-b.val, by omega⟩

theorem diffDigitOfPair_signed (a b : Fin 2) :
    ((diffDigitOfPair a b).val : ℤ)-1 = (a.val:ℤ) - (b.val:ℤ) := by
  unfold diffDigitOfPair
  push_cast
  omega

theorem diffDigit_regroup (f : Fin 3 → ℝ) :
    (1/4:ℝ) * (∑ a : Fin 2, ∑ b : Fin 2, f (diffDigitOfPair a b)) =
      ∑ d : Fin 3, diffDigitWeight d * f d := by
  norm_num [Fin.sum_univ_succ, diffDigitOfPair, diffDigitWeight]
  ring

/-- A bipartite relation with maximum degree M on both sides has joint
prefix mass at most M (3/8)^j. -/
theorem diffPrefix_relation_mass (j M : ℕ) (R : DiffWord j → DiffWord j → Prop)
    [DecidableRel R] (hrow : ∀ w, (univ.filter (R w)).card ≤ M)
    (hcol : ∀ v, (univ.filter (fun w => R w v)).card ≤ M) :
    (∑ w, ∑ v, if R w v then diffPrefixWeight j w * diffPrefixWeight j v else 0) ≤
      M*(3/8:ℝ)^j := by
  let W := diffPrefixWeight j
  have hr (w : DiffWord j) :
      (∑ v, if R w v then W w^2 else 0) ≤ (M:ℝ)*W w^2 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrow w) (sq_nonneg _)
  have hc (v : DiffWord j) :
      (∑ w, if R w v then W v^2 else 0) ≤ (M:ℝ)*W v^2 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcol v) (sq_nonneg _)
  have ht :
      2*(∑ w, ∑ v, if R w v then W w*W v else 0) ≤
      (∑ w, ∑ v, if R w v then W w^2 else 0) +
      (∑ w, ∑ v, if R w v then W v^2 else 0) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun w _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    by_cases hv : R w v
    · simp [hv]
      nlinarith only [sq_nonneg (W w - W v)]
    · simp [hv]
  have hr' := sum_le_sum (s := univ) (fun w _ => hr w)
  have hc' := sum_le_sum (s := univ) (fun v _ => hc v)
  rw [sum_comm] at hc'
  rw [← mul_sum, diffPrefixWeight_sq_sum] at hr' hc'
  linarith only [ht, hr', hc']

/-- Count the allowed partners on each side of an affine strip. The
widths after solving for the two coordinates are B and B/λ, in units
of the generation scale. -/
theorem diffPrefix_affine_strip_mass (j : ℕ) {slope B : ℝ} (hSlope : 0 < slope) (hB : 0 ≤ B)
    (x : ℝ) :
    (∑ w, ∑ v, if diffPrefixCenter j w - slope*diffPrefixCenter j v ∈
      Set.Icc x (x+B*(4:ℝ)⁻¹^j) then diffPrefixWeight j w * diffPrefixWeight j v else 0)
      ≤ (max (⌊(B/slope)/3⌋₊ + 1) (⌊B/3⌋₊ + 1) : ℕ) * (3/8:ℝ)^j := by
  apply diffPrefix_relation_mass
  · intro w
    let c := (diffPrefixCenter j w - x - B*(4:ℝ)⁻¹^j)/slope
    refine le_trans (card_le_card ?_) ((diffPrefix_strip_card j c (B/slope)
      (div_nonneg hB hSlope.le)).trans (le_max_left _ _))
    intro v hv
    have h := (mem_filter.mp hv).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · exact (div_le_iff₀ hSlope).mpr (by linarith [h.2])
    · apply (mul_le_mul_iff_left₀ hSlope).mp
      dsimp only [c]
      rw [add_mul, div_mul_cancel₀ _ hSlope.ne']
      have he : B/slope*(4:ℝ)⁻¹^j*slope = B*(4:ℝ)⁻¹^j := by field_simp
      rw [he]
      linarith [h.1]
  · intro v
    refine le_trans (card_le_card ?_) ((diffPrefix_strip_card j (x+slope*diffPrefixCenter j v) B hB).trans
      (le_max_right _ _))
    intro w hw
    have h := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨mem_univ _, by constructor <;> linarith [h.1,h.2]⟩

end Favard
