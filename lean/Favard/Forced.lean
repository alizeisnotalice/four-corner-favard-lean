import Favard.InteriorPositive

/-! A uniform comparison of active states with the tent mass at every depth. -/

noncomputable section
namespace Favard

/-- The indicator that a spatial state lies strictly inside the tent's support. -/
def activeState (x : ℝ) : ℝ := if |x| < 1 then 1 else 0

private theorem activeState_even (x : ℝ) : activeState (-x) = activeState x := by
  simp only [activeState, abs_neg]

private theorem transfer_active_even (u x : ℝ) : transfer u activeState (-x) = transfer u activeState x := by
  unfold transfer
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [show 4 * -x + transferDigit u i - transferDigit u j =
    -(4*x + transferDigit u j - transferDigit u i) by ring, activeState_even]

private theorem transfer_active_edge_pos {u x : ℝ} (hl : 1 ≤ u) (hu : u ≤ 3/2)
    (hx : 3/4 ≤ x) : transfer u activeState x = activeState x := by
  have hz (y : ℝ) (hy : 1 ≤ y) : activeState y = 0 :=
    ite_eq_right (not_lt_of_ge (hy.trans (le_abs_self y)))
  have hshift : activeState (4*x-3) = activeState x := by
    unfold activeState
    rw [abs_of_nonneg (by linarith : 0 ≤ 4*x-3), abs_of_nonneg (by linarith : 0 ≤ x)]
    simp only [show 4*x-3 < 1 ↔ x < 1 by constructor <;> intro h <;> linarith]
  rw [transfer_eq_nine, hz (4*x) (by linarith), hz (4*x+u) (by linarith),
    hz (4*x-u) (by linarith), hz (4*x+(3-u)) (by linarith), hz (4*x-(3-u)) (by linarith),
    hz (4*x+3) (by linarith), hz (4*x+u-(3-u)) (by linarith),
    hz (4*x+(3-u)-u) (by linarith), hshift]
  ring

theorem transfer_active_edge {u x : ℝ} (hl : 1 ≤ u) (hu : u ≤ 3/2) (hx : 3/4 ≤ |x|) :
    transfer u activeState x = activeState x := by
  rcases le_total 0 x with h | h
  · exact transfer_active_edge_pos hl hu (by simpa only [abs_of_nonneg h] using hx)
  · rw [← transfer_active_even u x, ← activeState_even x]
    exact transfer_active_edge_pos hl hu (by simpa only [abs_of_nonpos h] using hx)

theorem transfer_active_le {u : ℝ} (hl : 1 ≤ u) (hu : u ≤ 3/2) (x : ℝ) :
    transfer u activeState x ≤ activeState x + 64 * tent x := by
  rcases le_total (3/4 : ℝ) |x| with hx | hx
  · rw [transfer_active_edge hl hu hx]
    linarith only [tent_nonneg x]
  · have htent : 1/4 ≤ tent x := (show 1/4 ≤ 1-|x| by linarith).trans (le_max_left _ _)
    have hcap : transfer u activeState x ≤ 16 := by
      calc
        _ ≤ transfer u (fun _ => 1) x :=
          transfer_monotone u (fun y => by unfold activeState; split <;> norm_num) x
        _ = 16 := by norm_num [transfer_eq_nine]
    have hnonneg : 0 ≤ activeState x := by unfold activeState; split <;> norm_num
    linarith only [htent, hcap, hnonneg]

private theorem transfer_active_affine (u r : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    transfer u (fun y => activeState y + r * (f y - tent y)) x =
      transfer u activeState x + r * (transfer u f x - transfer u tent x) := by
  simp only [transfer, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]

private theorem transfer_iterate_active_le_aux {u : ℝ} (hl : 1 ≤ u) (hu : u ≤ 3/2)
    (m : ℕ) (x : ℝ) :
    ((transfer u)^[m] activeState) x ≤
      activeState x + 192 * (((transfer u)^[m] tent) x - tent x) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hbound : (transfer u)^[m] activeState ≤
        (fun y => activeState y + 192 * (((transfer u)^[m] tent) y - tent y)) := ih
    have h := transfer_monotone u hbound x
    rw [transfer_active_affine] at h
    simp only [Function.iterate_succ_apply']
    linarith only [h, transfer_active_le hl hu x, transfer_tent_lower hl hu x]

/-- The excess active mass is bounded by a fixed multiple of the tent mass. -/
theorem transfer_iterate_active_le {u : ℝ} (hl : 1 ≤ u) (hu : u ≤ 3/2) (m : ℕ) (x : ℝ) :
    ((transfer u)^[m] activeState) x ≤ activeState x + 192 * ((transfer u)^[m] tent) x := by
  linarith only [transfer_iterate_active_le_aux hl hu m x, tent_nonneg x]

private theorem transfer_iterate_tent_ge {u : ℝ} (hl : 1 ≤ u) (hu : u ≤ 3/2)
    (m : ℕ) (x : ℝ) : tent x ≤ ((transfer u)^[m] tent) x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hbound : tent ≤ (transfer u)^[m] tent := ih
    have h := transfer_monotone u hbound x
    rw [Function.iterate_succ_apply']
    linarith only [h, transfer_tent_lower hl hu x, tent_nonneg x]

/-- On each closed subinterval of `(-1,1)`, the active-to-tent comparison is uniform in depth. -/
theorem transfer_iterate_active_le_tent {u ε x : ℝ} (hl : 1 ≤ u) (hu : u ≤ 3/2) (m : ℕ)
    (hε : 0 < ε) (hx : |x| ≤ 1 - ε) :
    ((transfer u)^[m] activeState) x ≤ (192 + 1/ε) * ((transfer u)^[m] tent) x := by
  have htent : ε ≤ tent x := (show ε ≤ 1-|x| by linarith).trans (le_max_left _ _)
  have h := mul_le_mul_of_nonneg_left (htent.trans (transfer_iterate_tent_ge hl hu m x))
    (by positivity : 0 ≤ 1/ε)
  rw [div_mul_cancel₀ 1 hε.ne'] at h
  have ha : activeState x = 1 := ite_eq_left (by linarith)
  rw [add_mul]
  linarith only [transfer_iterate_active_le hl hu m x, ha, h]

end Favard
