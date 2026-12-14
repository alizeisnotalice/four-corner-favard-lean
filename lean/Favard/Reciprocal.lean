import Favard.RateContinuity

/-! The reciprocal criterion in inverse-rate, (1)–(3). The numerator
stops changing at depth j, independently of the later denominator. -/
noncomputable section
open Filter Topology
namespace Favard

theorem recipCost_nonneg (t : ℝ) (k : ℕ) : 0 ≤ recipCost t k :=
  mul_nonneg (zero_le_one.trans (energy_ge_one _ _)) (le_max_right _ _)

theorem reciprocal_step (k : ℕ) {t : ℝ} (hl : 1/2 < t) (hu : t ≤ 1) :
    energy (k+1) t / energyIncrement (k+1) t - energy k t / energyIncrement k t =
    2 + energy (k+1) t * (1 / energyIncrement (k+1) t - 1 / energyIncrement k t) := by
  have h : energy (k+1) t - energy k t = 2 * energyIncrement k t := by
    unfold energyIncrement
    ring
  have hd := energyIncrement_pos k hl hu
  have he : (energy (k+1) t - energy k t) / energyIncrement k t = 2 := by
    rw [h, mul_div_cancel_right₀ _ hd.ne']
  rw [← he]
  ring

theorem energy_ratio_bound {j k : ℕ} (hjk : j ≤ k) {t : ℝ} (hl : 1/2 < t) (hu : t ≤ 1) :
    energy j t / energyIncrement k t ≤
      1 / tilt t + 2*j + ∑ i ∈ Finset.range k, recipCost t i := by
  induction k generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp [energy_zero, energyIncrement_zero hl.le hu, tilt]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    have hpos := zero_le_one.trans (energy_ge_one (k+1) t)
    have he : energy (k+1) t * (1 / energyIncrement (k+1) t - 1 / energyIncrement k t)
        ≤ recipCost t k := mul_le_mul_of_nonneg_left (le_max_left _ _) hpos
    rcases Nat.eq_or_lt_of_le hjk with rfl | h
    · push_cast
      linarith only [reciprocal_step k hl hu, he, ih (le_refl k)]
    · have hm : Monotone (fun i => energy i t) :=
        monotone_nat_of_le_succ (fun i => energy_le_succ i t)
      have hf : energy j t * (1 / energyIncrement (k+1) t - 1 / energyIncrement k t)
          ≤ recipCost t k :=
        (mul_le_mul_of_nonneg_left (le_max_left _ 0)
          (zero_le_one.trans (energy_ge_one j t))).trans
            (mul_le_mul_of_nonneg_right (hm hjk) (le_max_right _ _))
      rw [mul_sub, mul_one_div, mul_one_div] at hf
      linarith only [hf, ih (Nat.le_of_lt_succ h)]

theorem energy_ratio_limit {t D : ℝ} (hl : 1/2 < t) (hu : t ≤ 1)
    (hD : Tendsto (fun k => energyIncrement k t) atTop (𝓝 D))
    (hs : Summable (recipCost t)) :
    0 < D ∧ ∀ j : ℕ, energy j t / D ≤ 1 / tilt t + 2*j + ∑' i, recipCost t i := by
  have hb (j : ℕ) : energy j t ≤ (1 / tilt t + 2*j + ∑' i, recipCost t i) * D := by
    apply ge_of_tendsto ((tendsto_const_nhds.add hs.hasSum.tendsto_sum_nat).mul hD)
    filter_upwards [eventually_ge_atTop j] with k hk
    exact (div_le_iff₀ (energyIncrement_pos k hl hu)).mp (energy_ratio_bound hk hl hu)
  have hpos : 0 < D := by
    have hd : 0 ≤ D := ge_of_tendsto hD (Eventually.of_forall fun k =>
      (energyIncrement_pos k hl hu).le)
    refine lt_of_le_of_ne hd ?_
    rintro rfl
    have he := hb 0
    norm_num [energy_zero] at he
  exact ⟨hpos, fun j => (div_le_iff₀ hpos).mpr (hb j)⟩

end Favard
