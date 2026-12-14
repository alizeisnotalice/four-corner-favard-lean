import Favard.TentBound

/-! A smaller uniform rate suffices for strict interior positivity and
for summing the geometric loss from forced extreme digits. This argument
does not need the 40-knot auxiliary spline. -/
noncomputable section
namespace Favard

private theorem tent_lower_left {x : ℝ} (h : x ≤ 0) : 1+x ≤ tent x := by
  simp only [tent, abs_of_nonpos h, sub_neg_eq_add]
  exact le_max_left _ _

private theorem tent_lower_right {x : ℝ} (h : 0 ≤ x) : 1-x ≤ tent x := by
  rw [tent, abs_of_nonneg h]
  exact le_max_left _ _

theorem transfer_tent_even (u x : ℝ) : transfer u tent (-x) = transfer u tent x := by
  unfold transfer
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [show 4 * -x + transferDigit u i - transferDigit u j =
    -(4*x + transferDigit u j - transferDigit u i) by ring, tent, tent, abs_neg]

private theorem tent_four_centers {r u : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 3)
    (hl : 1 ≤ u) (hu : u ≤ 3/2) :
    4-r ≤ 3 * (4 * tent r + 2 * (tent (r-u) + tent (r-(3-u))) + tent (r-3)) := by
  have h0 := tent_nonneg r
  have h1 := tent_nonneg (r-u)
  have h2 := tent_nonneg (r-(3-u))
  have h3 := tent_nonneg (r-3)
  rcases le_total r u with h | h
  · have ha := tent_lower_left (show r-u ≤ 0 by linarith)
    rcases le_total r 1 with h' | h'
    · linarith [tent_lower_right hr]
    · linarith
  rcases le_total r (3-u) with h' | h'
  · linarith [tent_lower_right (show 0 ≤ r-u by linarith),
      tent_lower_left (show r-(3-u) ≤ 0 by linarith)]
  · have hb := tent_lower_left (show r-3 ≤ 0 by linarith)
    rcases le_total r (5/2) with h'' | h''
    · linarith [tent_lower_right (show 0 ≤ r-(3-u) by linarith)]
    · linarith

/-- A direct lower comparison at every state, uniform over the entire parameter band. -/
theorem transfer_tent_lower {u : ℝ} (hl : 1 ≤ u) (hu : u ≤ 3/2) (x : ℝ) :
    (4/3) * tent x ≤ transfer u tent x := by
  rcases le_total (3/4:ℝ) |x| with hx | hx
  · rw [transfer_tent_edge hl hu hx]
    linarith [tent_nonneg x]
  have he : transfer u tent |x| = transfer u tent x := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, transfer_tent_even]
  rw [← he, transfer_eq_nine, show tent x = 1-|x| from max_eq_left (by linarith)]
  linarith only [tent_four_centers (show 0 ≤ 4*|x| by positivity) (by linarith) hl hu,
    tent_nonneg (4*|x|+u), tent_nonneg (4*|x|+(3-u)), tent_nonneg (4*|x|+3),
    tent_nonneg (4*|x|+u-(3-u)), tent_nonneg (4*|x|+(3-u)-u)]

theorem transfer_tent_upper {u : ℝ} (hl : 1 ≤ u) (hu : u ≤ 3/2) (x : ℝ) :
    transfer u tent x ≤ 64 * tent x := by
  rcases le_total (3/4:ℝ) |x| with hx | hx
  · rw [transfer_tent_edge hl hu hx]
    linarith [tent_nonneg x]
  have h : transfer u tent x ≤ transfer u (fun _ => 1) x :=
    transfer_monotone u (fun y => max_le (sub_le_self _ (abs_nonneg y)) zero_le_one) x
  rw [transfer_eq_nine u (fun _ => 1)] at h
  linarith [show 1-|x| ≤ tent x from le_max_left _ _]

theorem autocorrelation_step_compare (n : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) (x : ℝ) :
    (1/3) * autocorrelation n t x ≤ autocorrelation (n+1) t x ∧
    autocorrelation (n+1) t x ≤ 16 * autocorrelation n t x := by
  induction n generalizing x with
  | zero =>
    have hd : 0 < 1+t := by linarith
    have h₁ : 1 ≤ normShift t := (le_div_iff₀ hd).mpr (by linarith)
    have h₂ : normShift t ≤ 3/2 := (div_le_iff₀ hd).mpr (by linarith)
    have he : autocorrelation 0 t = tent := funext (autocorrelation_zero t)
    rw [autocorrelation_succ, he]
    constructor <;> linarith [transfer_tent_lower h₁ h₂ x, transfer_tent_upper h₁ h₂ x]
  | succ n ih =>
    have hlo : (fun y => (1/3) * autocorrelation n t y) ≤ autocorrelation (n+1) t :=
      fun y => (ih y).1
    have hhi : autocorrelation (n+1) t ≤ (fun y => 16 * autocorrelation n t y) :=
      fun y => (ih y).2
    have h := transfer_monotone (normShift t) hlo x
    have h' := transfer_monotone (normShift t) hhi x
    rw [transfer_const_mul] at h h'
    rw [autocorrelation_succ (n+1), autocorrelation_succ n t x]
    constructor <;> linarith

theorem energyIncrement_compare (n : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    (1/3) * energyIncrement n t ≤ energyIncrement (n+1) t ∧
    energyIncrement (n+1) t ≤ 16 * energyIncrement n t := by
  rw [energyIncrement_eq_autocorrelation (n+1) hl hu,
    energyIncrement_eq_autocorrelation n hl hu]
  obtain ⟨h,h'⟩ := autocorrelation_step_compare n hl hu (3 - normShift t - normShift t)
  constructor <;> linarith

theorem energyIncrement_growth (j k : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    (1/3:ℝ)^k * energyIncrement j t ≤ energyIncrement (j+k) t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 1/3)).trans
      (energyIncrement_compare (j+k) hl hu).1

theorem energyIncrement_pos (k : ℕ) {t : ℝ} (hl : 1/2 < t) (hu : t ≤ 1) :
    0 < energyIncrement k t := by
  have h := energyIncrement_growth 0 k hl.le hu
  rw [zero_add, energyIncrement_zero hl.le hu] at h
  exact lt_of_lt_of_le (mul_pos (by positivity) (div_pos (by linarith) (by linarith))) h

end Favard
