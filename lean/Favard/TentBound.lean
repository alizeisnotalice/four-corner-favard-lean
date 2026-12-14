import Favard.Transfer

/-! The tent is an exact eigenfunction at the tiling slope.
A uniform perturbation bound gives two-sided control at each finite depth. -/

noncomputable section
namespace Favard

theorem tent_nonneg (x : ℝ) : 0 ≤ tent x := le_max_right _ _

theorem tent_lipschitz (x y : ℝ) : |tent x - tent y| ≤ |x-y| := by
  refine (abs_max_sub_max_le_abs (1-|x|) (1-|y|) 0).trans ?_
  rw [show 1-|x|-(1-|y|) = |y|-|x| by ring, abs_sub_comm |y| |x|]
  exact abs_abs_sub_abs_le_abs_sub _ _

/-- The second difference representation makes the refinement telescope. -/
private theorem tent_second_diff (x : ℝ) :
    tent x = max (x+1) 0 - 2 * max x 0 + max (x-1) 0 := by
  rw [tent]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_left (by linarith : 0 ≤ x+1)]
    rcases le_total x 1 with h | h
    · rw [max_eq_left (by linarith : 0 ≤ 1-x), max_eq_right (by linarith : x-1 ≤ 0)]
      ring
    · rw [max_eq_right (by linarith : 1-x ≤ 0), max_eq_left (by linarith : 0 ≤ x-1)]
      ring
  · rw [abs_of_nonpos hx, max_eq_right hx, max_eq_right (by linarith : x-1 ≤ 0),
      show 1 - -x = x+1 by ring]
    ring

theorem transfer_one_tent (x : ℝ) : transfer 1 tent x = 4 * tent x := by
  have he : 4 * tent x = max (4*(x+1)) 0 - 2 * max (4*x) 0 + max (4*(x-1)) 0 := by
    rw [tent_second_diff, mul_add, mul_sub, mul_left_comm (4:ℝ) 2]
    simp only [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4), mul_zero]
  rw [he, transfer_eq_nine]
  simp_rw [tent_second_diff]
  ring_nf

/-- At the edges the terms depending on the slope vanish identically. -/
theorem transfer_tent_edge {u x : ℝ} (hl : 1 ≤ u) (hu : u ≤ 3/2) (hx : 3/4 ≤ |x|) :
    transfer u tent x = 4 * tent x := by
  have hz (y : ℝ) (h₁ : 4*x-2 ≤ y) (h₂ : y ≤ 4*x+2) : tent y = 0 := by
    refine max_eq_right ?_
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h] at hx
      linarith [le_abs_self y]
    · rw [abs_of_nonpos h] at hx
      linarith [neg_le_abs y]
  have he (a : ℝ) (ha : 1 ≤ a) (hb : a ≤ 3/2) :
      transfer a tent x = tent (4*x+3) + tent (4*x-3) := by
    rw [transfer_eq_nine, hz (4*x) (by linarith) (by linarith),
      hz (4*x+a) (by linarith) (by linarith), hz (4*x-a) (by linarith) (by linarith),
      hz (4*x+(3-a)) (by linarith) (by linarith), hz (4*x-(3-a)) (by linarith) (by linarith),
      hz (4*x+a-(3-a)) (by linarith) (by linarith), hz (4*x+(3-a)-a) (by linarith) (by linarith)]
    ring
  rw [← transfer_one_tent, he u hl hu, he 1 le_rfl (by norm_num)]

theorem transfer_tent_abs_error {p : ℝ} (hp : 0 ≤ p) (x : ℝ) :
    |transfer (1+2*p) tent x - 4 * tent x| ≤ 24*p := by
  have h (a b d : ℝ) (h₁ : -d ≤ a-b) (h₂ : a-b ≤ d) :
      -d ≤ tent a - tent b ∧ tent a - tent b ≤ d :=
    abs_le.mp ((tent_lipschitz a b).trans (abs_le.mpr ⟨h₁,h₂⟩))
  have h₁ := h (4*x+(1+2*p)) (4*x+1) (2*p) (by linarith) (by linarith)
  have h₂ := h (4*x-(1+2*p)) (4*x-1) (2*p) (by linarith) (by linarith)
  have h₃ := h (4*x+(3-(1+2*p))) (4*x+(3-1)) (2*p) (by linarith) (by linarith)
  have h₄ := h (4*x-(3-(1+2*p))) (4*x-(3-1)) (2*p) (by linarith) (by linarith)
  have h₅ := h (4*x+(1+2*p)-(3-(1+2*p))) (4*x+1-(3-1)) (4*p) (by linarith) (by linarith)
  have h₆ := h (4*x+(3-(1+2*p))-(1+2*p)) (4*x+(3-1)-1) (4*p) (by linarith) (by linarith)
  rw [← transfer_one_tent, transfer_eq_nine, transfer_eq_nine]
  exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.1,h₃.1,h₄.1,h₅.1,h₆.1],
    by linarith only [h₁.2,h₂.2,h₃.2,h₄.2,h₅.2,h₆.2]⟩

theorem transfer_tent_bounds {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4) (x : ℝ) :
    (4 * (1-24*p)) * tent x ≤ transfer (1+2*p) tent x ∧
    transfer (1+2*p) tent x ≤ (4 * (1+24*p)) * tent x := by
  rcases le_total (3/4 : ℝ) |x| with hx | hx
  · rw [transfer_tent_edge (by linarith) (by linarith) hx]
    constructor <;> linarith only [mul_nonneg hp (tent_nonneg x)]
  · have ht : 1/4 ≤ tent x := le_trans (by linarith : 1/4 ≤ 1-|x|) (le_max_left _ _)
    obtain ⟨h₁,h₂⟩ := abs_le.mp (transfer_tent_abs_error hp x)
    constructor <;> linarith only [h₁, h₂, mul_le_mul_of_nonneg_left ht hp]

theorem transfer_monotone (u : ℝ) : Monotone (transfer u) := by
  intro f g h x
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h _

/-- Iterate the one-step comparison for the normalized autocorrelation. -/
theorem autocorrelation_tent_bounds (n : ℕ) {t p : ℝ} (hs : normShift t = 1+2*p)
    (hp : 0 ≤ p) (hp' : p ≤ 1/24) (x : ℝ) :
    (1-24*p)^n * tent x ≤ autocorrelation n t x ∧
    autocorrelation n t x ≤ (1+24*p)^n * tent x := by
  induction n generalizing x with
  | zero => simp [autocorrelation_zero]
  | succ n ih =>
    have h₁ : (fun y => (1-24*p)^n * tent y) ≤ autocorrelation n t := fun y => (ih y).1
    have h₂ : autocorrelation n t ≤ (fun y => (1+24*p)^n * tent y) := fun y => (ih y).2
    have hlo := transfer_monotone (1+2*p) h₁ x
    have hhi := transfer_monotone (1+2*p) h₂ x
    rw [transfer_const_mul] at hlo hhi
    obtain ⟨h₃,h₄⟩ := transfer_tent_bounds hp (by linarith) x
    have ha := (mul_le_mul_of_nonneg_left h₃ (pow_nonneg (by linarith : 0 ≤ 1-24*p) n)).trans hlo
    have hb := hhi.trans (mul_le_mul_of_nonneg_left h₄ (pow_nonneg (by linarith : 0 ≤ 1+24*p) n))
    rw [autocorrelation_succ, hs, pow_succ, pow_succ]
    constructor
    · linarith only [ha]
    · linarith only [hb]

/-- Pointwise control near the tiling slope, including the endpoint `t = 1/2`. -/
theorem energyIncrement_tent_bounds (n : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1)
    (hp' : (t-1/2)/(1+t) ≤ 1/24) :
    let p := (t-1/2)/(1+t)
    p * (1-24*p)^n ≤ energyIncrement n t ∧ energyIncrement n t ≤ p * (1+24*p)^n := by
  let p := (t-1/2)/(1+t)
  have hd : 0 < 1+t := by linarith
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hl) hd.le
  have hs : normShift t = 1+2*p := by
    unfold normShift p
    field_simp
    ring
  let z := 3 - normShift t - normShift t
  have hz : (1/4 : ℝ) * tent z = p := by
    have h := energyIncrement_zero hl hu
    rw [energyIncrement_eq_autocorrelation 0 hl hu, autocorrelation_zero] at h
    exact h
  obtain ⟨ha,hb⟩ := autocorrelation_tent_bounds n hs hp hp' z
  change p * (1-24*p)^n ≤ energyIncrement n t ∧ energyIncrement n t ≤ p * (1+24*p)^n
  rw [energyIncrement_eq_autocorrelation n hl hu]
  constructor
  · linarith only [ha, congrArg (fun y => y * (1-24*p)^n) hz]
  · linarith only [hb, congrArg (fun y => y * (1+24*p)^n) hz]

end Favard
