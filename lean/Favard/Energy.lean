import Favard.Basic

/-! Multiplicity in the coordinate (x + t y)/(1 + t).
Each projected word contributes one copy of a closed interval. Boundary points
therefore retain all their multiplicities, even when two copies just touch. -/

noncomputable section
open MeasureTheory Set Filter
namespace Favard

def normShift (t : ℝ) : ℝ := 3 * t / (1 + t)

def fourCopies (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (4 * x) + f (4 * x - normShift t) + f (4 * x - (3 - normShift t)) + f (4 * x - 3)

def Z : ℕ → ℝ → ℝ → ℝ
  | 0, _ => (Icc (0 : ℝ) 1).indicator (fun _ => 1)
  | n + 1, t => fourCopies t (Z n t)

theorem Z_succ (n : ℕ) (t x : ℝ) :
    Z (n+1) t x = Z n t (4*x) + Z n t (4*x - normShift t) +
      Z n t (4*x - (3 - normShift t)) + Z n t (4*x - 3) := rfl

theorem Z_nonneg (n : ℕ) (t x : ℝ) : 0 ≤ Z n t x := by
  induction n generalizing x with
  | zero => simp [Z, Set.indicator]; split <;> norm_num
  | succ n ih =>
    rw [Z_succ]
    exact add_nonneg (add_nonneg (add_nonneg (ih _) (ih _)) (ih _)) (ih _)

theorem Z_le_pow (n : ℕ) (t x : ℝ) : Z n t x ≤ 4 ^ n := by
  induction n generalizing x with
  | zero => simp [Z, Set.indicator]; split <;> norm_num
  | succ n ih =>
    rw [Z_succ, pow_succ]
    linarith only [ih (4*x), ih (4*x - normShift t), ih (4*x - (3 - normShift t)), ih (4*x-3)]

theorem integrable_fourCopies {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) :
    Integrable (fourCopies t f) := by
  have h (a : ℝ) : Integrable (fun x : ℝ => f (4 * x - a)) :=
    (hf.comp_sub_right a).comp_mul_left' (by norm_num)
  exact (((hf.comp_mul_left' (R := 4) (by norm_num)).add (h (normShift t))).add
    (h (3 - normShift t))).add (h 3)

theorem integral_fourCopies {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) :
    (∫ x, fourCopies t f x) = ∫ x, f x := by
  have h (a : ℝ) : Integrable (fun x : ℝ => f (4 * x - a)) :=
    (hf.comp_sub_right a).comp_mul_left' (by norm_num)
  have h0 := hf.comp_mul_left' (R := 4) (by norm_num)
  have hI (a : ℝ) : (∫ x : ℝ, f (4 * x - a)) = (4 : ℝ)⁻¹ * ∫ x, f x := by
    rw [Measure.integral_comp_mul_left (fun y => f (y - a)) 4, integral_sub_right_eq_self]
    norm_num
  unfold fourCopies
  have ha : Integrable (fun x => f (4*x) + f (4*x - normShift t)) := h0.add (h _)
  have hb : Integrable (fun x => f (4*x) + f (4*x - normShift t) + f (4*x - (3 - normShift t))) :=
    ha.add (h _)
  rw [integral_add hb (h _), integral_add ha (h _),
    integral_add h0 (h _), hI, hI, hI, Measure.integral_comp_mul_left f 4]
  norm_num
  ring

theorem integrable_Z (n : ℕ) (t : ℝ) : Integrable (Z n t) := by
  induction n with
  | zero =>
    rw [Z, integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const measure_Icc_lt_top.ne
  | succ n ih => exact integrable_fourCopies ih t

theorem integral_Z (n : ℕ) (t : ℝ) : (∫ x, Z n t x) = 1 := by
  induction n with
  | zero => rw [Z, integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc]; norm_num
  | succ n ih => exact (integral_fourCopies (integrable_Z n t) t).trans ih

theorem integrable_Z_sq (n : ℕ) (t : ℝ) : Integrable (fun x => Z n t x ^ 2) := by
  simp_rw [sq]
  have h := integrable_Z n t
  exact h.mul_bdd h.aestronglyMeasurable (c := 4 ^ n) (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Z_nonneg n t x)]
    exact Z_le_pow n t x)

def energy (n : ℕ) (t : ℝ) : ℝ := ∫ x, Z n t x ^ 2

def energyIncrement (n : ℕ) (t : ℝ) : ℝ := (energy (n+1) t - energy n t) / 2

theorem energy_zero (t : ℝ) : energy 0 t = 1 := by
  unfold energy
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) (integral_Z 0 t)
  simp [Z, Set.indicator]

theorem energy_le_succ (n : ℕ) (t : ℝ) : energy n t ≤ energy (n+1) t := by
  unfold energy
  rw [← integral_fourCopies (integrable_Z_sq n t) t]
  apply integral_mono (integrable_fourCopies (integrable_Z_sq n t) t) (integrable_Z_sq _ _)
  intro x
  simp only [fourCopies, Z_succ]
  have h (a b : ℝ) : 0 ≤ Z n t a * Z n t b := mul_nonneg (Z_nonneg _ _ _) (Z_nonneg _ _ _)
  nlinarith only [h (4*x) (4*x - normShift t), h (4*x) (4*x - (3 - normShift t)),
    h (4*x) (4*x-3), h (4*x - normShift t) (4*x - (3 - normShift t)),
    h (4*x - normShift t) (4*x-3), h (4*x - (3 - normShift t)) (4*x-3)]

theorem energyIncrement_nonneg (n : ℕ) (t : ℝ) : 0 ≤ energyIncrement n t :=
  div_nonneg (sub_nonneg.mpr (energy_le_succ n t)) (by norm_num)

theorem energy_eq_sum (n : ℕ) (t : ℝ) :
    energy n t = 1 + 2 * ∑ j ∈ Finset.range n, energyIncrement j t := by
  induction n with
  | zero => simp [energy_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, ← ih, energyIncrement]
    ring

private theorem mem_slope_succ (n : ℕ) (t y : ℝ) :
    y ∈ projected (n+1) 1 t ↔
      4*y ∈ projected n 1 t ∨ 4*y - 3*t ∈ projected n 1 t ∨
      4*y - 3 ∈ projected n 1 t ∨ 4*y - 3*(1+t) ∈ projected n 1 t := by
  constructor
  · rintro ⟨⟨a,b⟩, ⟨ha,hb⟩, rfl⟩
    rw [cantor] at ha hb
    rcases ha with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩ <;> rcases hb with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
    · exact Or.inl ⟨(p,q), ⟨hp,hq⟩, by dsimp; ring⟩
    · exact Or.inr (Or.inl ⟨(p,q), ⟨hp,hq⟩, by dsimp; ring⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨(p,q), ⟨hp,hq⟩, by dsimp; ring⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨(p,q), ⟨hp,hq⟩, by dsimp; ring⟩))
  · have hL (a : ℝ) (ha : a ∈ cantor n) : a/4 ∈ cantor (n+1) := by
      rw [cantor]; exact Or.inl ⟨a,ha,rfl⟩
    have hR (a : ℝ) (ha : a ∈ cantor n) : (a+3)/4 ∈ cantor (n+1) := by
      rw [cantor]; exact Or.inr ⟨a,ha,rfl⟩
    rintro (⟨⟨p,q⟩,⟨hp,hq⟩,he⟩ | ⟨⟨p,q⟩,⟨hp,hq⟩,he⟩ |
      ⟨⟨p,q⟩,⟨hp,hq⟩,he⟩ | ⟨⟨p,q⟩,⟨hp,hq⟩,he⟩)
    · exact ⟨(p/4,q/4), ⟨hL p hp,hL q hq⟩, by dsimp at he ⊢; linarith⟩
    · exact ⟨(p/4,(q+3)/4), ⟨hL p hp,hR q hq⟩, by dsimp at he ⊢; linarith⟩
    · exact ⟨((p+3)/4,q/4), ⟨hR p hp,hL q hq⟩, by dsimp at he ⊢; linarith⟩
    · exact ⟨((p+3)/4,(q+3)/4), ⟨hR p hp,hR q hq⟩, by dsimp at he ⊢; linarith⟩

private theorem add_pos_iff_either {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < a+b ↔ 0 < a ∨ 0 < b := by
  constructor
  · intro h
    by_cases h' : 0 < a
    · exact .inl h'
    · exact .inr (by linarith)
  · rintro (h | h) <;> linarith

theorem Z_pos_iff (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    0 < Z n t x ↔ (1+t)*x ∈ projected n 1 t := by
  have h : 0 < 1+t := by linarith
  induction n generalizing x with
  | zero =>
    have h0 : 0 < Z 0 t x ↔ x ∈ Icc (0 : ℝ) 1 := by
      by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [Z, hx]
    rw [h0]
    constructor
    · intro hx
      exact ⟨(x,x), ⟨hx,hx⟩, by dsimp; ring⟩
    · rintro ⟨⟨p,q⟩,⟨hp,hq⟩,he⟩
      change p ∈ Icc (0 : ℝ) 1 at hp
      change q ∈ Icc (0 : ℝ) 1 at hq
      dsimp at he
      exact ⟨(mul_nonneg_iff_of_pos_left h).mp (by nlinarith [hp.1,hq.1]),
        (mul_le_mul_iff_right₀ h).mp (by nlinarith [hp.2,hq.2])⟩
  | succ n ih =>
    have hn (a : ℝ) := Z_nonneg n t a
    rw [Z_succ, add_pos_iff_either (add_nonneg (add_nonneg (hn _) (hn _)) (hn _)) (hn _),
      add_pos_iff_either (add_nonneg (hn _) (hn _)) (hn _), add_pos_iff_either (hn _) (hn _)]
    simp only [ih, mem_slope_succ, or_assoc]
    have hs : (1+t) * normShift t = 3*t := by unfold normShift; field_simp
    rw [show (1+t)*(4*x) = 4*((1+t)*x) by ring,
      show (1+t)*(4*x-normShift t) = 4*((1+t)*x)-3*t by linarith,
      show (1+t)*(4*x-(3-normShift t)) = 4*((1+t)*x)-3 by linarith,
      show (1+t)*(4*x-3) = 4*((1+t)*x)-3*(1+t) by ring]

theorem Z_pos_set (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    {x | 0 < Z n t x} = (fun x => (1+t)*x) ⁻¹' projected n 1 t :=
  Set.ext (Z_pos_iff n ht)

theorem volume_Z_pos (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    volume.real {x | 0 < Z n t x} = slopeLength n t / (1+t) := by
  have h : 0 < 1+t := by linarith
  rw [Z_pos_set n ht, Measure.real, Real.volume_preimage_mul_left h.ne', ENNReal.toReal_mul,
    abs_of_pos (inv_pos.mpr h), ENNReal.toReal_ofReal (inv_pos.mpr h).le, mul_comm, ← div_eq_mul_inv]
  rfl

theorem energy_ge_one (n : ℕ) (t : ℝ) : 1 ≤ energy n t := by
  induction n with
  | zero => exact (energy_zero t).ge
  | succ n ih => exact ih.trans (energy_le_succ n t)

theorem Z_pos_subset (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    {x | 0 < Z n t x} ⊆ Icc (0 : ℝ) 1 := by
  have aux (k : ℕ) : cantor k ⊆ Icc (0 : ℝ) 1 := by
    induction k with
    | zero => exact Set.Subset.rfl
    | succ k ih =>
      intro x hx
      rw [cantor] at hx
      rcases hx with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩ <;>
        constructor <;> linarith [(ih hp).1, (ih hp).2]
  intro x hx
  have h : 0 < 1+t := by linarith
  obtain ⟨⟨p,q⟩, ⟨hp,hq⟩, he⟩ := (Z_pos_iff n ht x).mp hx
  dsimp at he
  exact ⟨(mul_nonneg_iff_of_pos_left h).mp (by nlinarith [(aux n hp).1,(aux n hq).1]),
    (mul_le_mul_iff_right₀ h).mp (by nlinarith [(aux n hp).2,(aux n hq).2])⟩

/-- The second moment yields a pointwise lower bound on the projected length. -/
theorem one_le_volume_mul_energy (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ volume.real {x | 0 < Z n t x} * energy n t := by
  let s := {x | 0 < Z n t x}
  have hs : volume s ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (Z_pos_subset n ht)) measure_Icc_lt_top).ne
  have hz (x : ℝ) (hx : x ∉ s) : Z n t x = 0 :=
    le_antisymm (le_of_not_gt hx) (Z_nonneg n t x)
  have h1 : (∫ x in s, Z n t x) = 1 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hz).trans (integral_Z n t)
  have h2 : (∫ x in s, Z n t x ^ 2) = energy n t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hz x hx]; norm_num
  have h3 : (∫ x in s, 2 * energy n t * Z n t x - Z n t x ^ 2) ≤
      ∫ _ in s, energy n t ^ 2 := by
    apply integral_mono (((integrable_Z n t).integrableOn.const_mul _).sub
      (integrable_Z_sq n t).integrableOn) (integrableOn_const hs)
    intro x
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg (energy n t - Z n t x)]
  rw [integral_sub ((integrable_Z n t).integrableOn.const_mul _) (integrable_Z_sq n t).integrableOn,
    integral_const_mul, h1, h2, setIntegral_const, smul_eq_mul] at h3
  have hp : 0 < energy n t := lt_of_lt_of_le zero_lt_one (energy_ge_one n t)
  apply (mul_le_mul_iff_left₀ hp).mp
  change 1 * energy n t ≤ volume.real s * energy n t * energy n t
  linarith

theorem slopeLength_lower_energy (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (1+t) / energy n t ≤ slopeLength n t := by
  have h := one_le_volume_mul_energy n ht
  rw [volume_Z_pos n ht, div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1+t), one_mul] at h
  exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one (energy_ge_one n t))).mpr h

end Favard
