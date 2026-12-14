import Favard.Forced

/-! Controlling the enlarged active strip used in the smoothed-law upper comparison. -/
noncomputable section
namespace Favard

/-- Indicator of the radius-two spatial strip, including its boundary. -/
def refinedWideState (x : ℝ) : ℝ := if |x| ≤ 2 then 1 else 0

private theorem wideState_nonneg (x : ℝ) : 0 ≤ refinedWideState x := by
  unfold refinedWideState
  split <;> norm_num

private theorem transfer_wide_even (u x : ℝ) :
    transfer u refinedWideState (-x) = transfer u refinedWideState x := by
  unfold transfer
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [show 4 * -x + transferDigit u i - transferDigit u j =
    -(4*x + transferDigit u j - transferDigit u i) by ring]
  simp only [refinedWideState,abs_neg]

private theorem transfer_wide_collar {u η x : ℝ} (hη : 0 < η)
    (hl : 1+η ≤ u) (hu : u ≤ 3/2) (hx : 1-η/8 ≤ x) :
    transfer u refinedWideState x ≤ refinedWideState x := by
  have hz (y : ℝ) (hy : 2 < y) : refinedWideState y = 0 :=
    ite_eq_right (not_le.mpr (hy.trans_le (le_abs_self y)))
  rw [transfer_eq_nine, hz (4*x) (by linarith), hz (4*x+u) (by linarith),
    hz (4*x-u) (by linarith), hz (4*x+(3-u)) (by linarith),
    hz (4*x-(3-u)) (by linarith), hz (4*x+3) (by linarith),
    hz (4*x+u-(3-u)) (by linarith), hz (4*x+(3-u)-u) (by linarith)]
  simp only [mul_zero, add_zero, zero_add]
  by_cases h : x ≤ 2
  · have hb : |x| ≤ 2 := by rwa [abs_of_pos (by linarith : 0 < x)]
    rw [show refinedWideState x = 1 from ite_eq_left hb]
    unfold refinedWideState
    split <;> norm_num
  · rw [hz (4*x-3) (by linarith [lt_of_not_ge h]), hz x (lt_of_not_ge h)]

private theorem transfer_wide_step {u η : ℝ} (hη : 0 < η) (hl : 1+η ≤ u) (hu : u ≤ 3/2)
    (x : ℝ) : transfer u refinedWideState x ≤ refinedWideState x+(128/η)*tent x := by
  by_cases hx : 1-η/8 ≤ |x|
  · have hc : transfer u refinedWideState x ≤ refinedWideState x := by
      have h := transfer_wide_collar hη hl hu hx
      rcases le_total 0 x with hp | hn
      · simpa only [abs_of_nonneg hp] using h
      · simpa only [abs_of_nonpos hn, transfer_wide_even, refinedWideState, abs_neg] using h
    exact hc.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (tent_nonneg x)))
  · have ht : η/8 ≤ tent x := (show η/8 ≤ 1-|x| by linarith [lt_of_not_ge hx]).trans (le_max_left _ _)
    have hcap : refinedWideState ≤ (fun _ => (1:ℝ)) := fun y => by
      unfold refinedWideState
      split <;> norm_num
    have h := transfer_monotone u hcap x
    have he : transfer u (fun _ => (1:ℝ)) x = 16 := by rw [transfer_eq_nine]; norm_num
    rw [he] at h
    have hh := mul_le_mul_of_nonneg_left ht (show 0 ≤ 128/η by positivity)
    rw [show 128/η*(η/8)=16 by field_simp [hη.ne'] <;> ring] at hh
    linarith only [h,hh,wideState_nonneg x]

/-- At every depth the radius-two active mass is controlled by the original tent
mass, with a uniform constant over compact parameters away from the tiling slope. -/
theorem refined_wide_active_le_tent {u η ε x : ℝ} (hη : 0 < η) (hl : 1+η ≤ u) (hu : u ≤ 3/2)
    (hε : 0 < ε) (hx : |x| ≤ 1-ε) (m : ℕ) :
    ((transfer u)^[m] refinedWideState) x ≤
      (384/η+1/ε)*((transfer u)^[m] tent) x := by
  let T := transfer u
  let C := (384:ℝ)/η
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have hu₀ : 1 ≤ u := by linarith
  have hlocal (n : ℕ) (y : ℝ) :
      (T^[n] refinedWideState) y ≤ refinedWideState y + C*((T^[n] tent) y-tent y) := by
    induction n generalizing y with
    | zero => simp
    | succ n ih =>
      have hbound : T^[n] refinedWideState ≤
          (fun v => refinedWideState v+C*((T^[n] tent) v-tent v)) := ih
      have he := transfer_monotone u hbound y
      have hexpand : T (fun v => refinedWideState v+C*((T^[n] tent) v-tent v)) y =
          T refinedWideState y+C*(T (T^[n] tent) y-T tent y) := by
        simp only [T,transfer,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum,mul_sub]
      change T (T^[n] refinedWideState) y ≤
        T (fun v => refinedWideState v+C*((T^[n] tent) v-tent v)) y at he
      rw [hexpand] at he
      have hbase := transfer_tent_lower hu₀ hu y
      change (4/3:ℝ)*tent y ≤ T tent y at hbase
      have hgain := mul_le_mul_of_nonneg_left hbase hc
      have hC : C*(4/3) = C+128/η := by dsimp [C]; ring
      rw [← mul_assoc,hC,add_mul] at hgain
      simp only [Function.iterate_succ_apply']
      have hs := transfer_wide_step hη hl hu y
      change T refinedWideState y ≤ _ at hs
      linarith only [he,hgain,hs]
  have hbase (n : ℕ) (y : ℝ) : tent y ≤ (T^[n] tent) y := by
    induction n generalizing y with
    | zero => simp
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      have h := transfer_monotone u ih y
      change T tent y ≤ _ at h
      linarith only [h, transfer_tent_lower hu₀ hu y, tent_nonneg y]
  have ht : ε ≤ (T^[m] tent) x :=
    ((show ε ≤ 1-|x| by linarith).trans (le_max_left _ _)).trans (hbase m x)
  have hw : refinedWideState x ≤ 1 := by unfold refinedWideState; split <;> norm_num
  have ht' := mul_le_mul_of_nonneg_left ht (show 0 ≤ 1/ε by positivity)
  rw [div_mul_cancel₀ 1 hε.ne'] at ht'
  have hce : 0 ≤ C*tent x := mul_nonneg hc (tent_nonneg x)
  change (T^[m] refinedWideState) x ≤ (C+1/ε)*(T^[m] tent) x
  rw [add_mul]
  linarith only [hlocal m x,hw,ht',hce,show C*((T^[m] tent) x-tent x) =
    C*(T^[m] tent) x-C*tent x by ring]

end Favard
