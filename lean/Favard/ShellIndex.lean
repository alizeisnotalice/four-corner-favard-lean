import Favard.Shell

/-! Comparison of the dyadic shell index and the power scale. -/

noncomputable section
open Filter Topology

namespace Favard

private theorem log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

private theorem log_nat_atTop :
    Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem log_nat_bounds {n : ℕ} (hn : 0 < n) :
    (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) ∧
      Real.log (n : ℝ) < ((Nat.log 2 n : ℝ) + 1) * Real.log 2 := by
  have hlower : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hupper : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) n
  constructor
  · simpa only [Real.log_pow] using Real.log_le_log (by positivity) hlower
  · simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one] using
      Real.log_lt_log (by exact_mod_cast hn) hupper

theorem log_two_ratio :
    Tendsto (fun n : ℕ => (Nat.log 2 n : ℝ) / Real.log n) atTop (𝓝 (1 / Real.log 2)) := by
  have hinv : Tendsto (fun n : ℕ => (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp log_nat_atTop
  have hlower : Tendsto (fun n : ℕ => 1 / Real.log 2 - (Real.log (n : ℝ))⁻¹)
      atTop (𝓝 (1 / Real.log 2)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hceil := (log_nat_bounds (show 0 < n by omega)).2
    have hdiv := (div_lt_iff₀ log_two_pos).2 hceil
    apply (le_div_iff₀ hlog).2
    calc
      (1 / Real.log 2 - (Real.log (n : ℝ))⁻¹) * Real.log (n : ℝ) =
          Real.log (n : ℝ) / Real.log 2 - 1 := by field_simp
      _ ≤ Nat.log 2 n := by linarith
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hfloor := (log_nat_bounds (show 0 < n by omega)).1
    have hdiv := (le_div_iff₀ log_two_pos).2 hfloor
    calc
      (Nat.log 2 n : ℝ) / Real.log (n : ℝ) ≤
          (Real.log (n : ℝ) / Real.log 2) / Real.log (n : ℝ) :=
        div_le_div_of_nonneg_right hdiv hlog.le
      _ = 1 / Real.log 2 := by field_simp

private theorem log_radius_succ (k : ℕ) :
    Real.log (radius (k + 1)) = -((k : ℝ) + 2) * Real.log 2 := by
  rw [radius, Real.log_pow, one_div, Real.log_inv]
  push_cast
  ring

theorem shellInterior_of_power
    (h : ∀ ε : ℝ, 0 < ε → ∀ γ : ℝ, 0 < γ → γ < 1 / 2 →
      ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (n : ℝ) ^ (-1 + γ) ≤ radius (k + 1) →
        radius (k + 1) ≤ (n : ℝ) ^ (-γ) → |shell n k - 9 / 4 * Real.log 2| ≤ ε) :
    shellInterior := by
  intro ε hε δ hδ hδhalf
  have hγ : 0 < δ / 2 := by positivity
  have hlarge : ∀ᶠ n : ℕ in atTop, 2 * Real.log 2 / (δ / 2) ≤ Real.log (n : ℝ) :=
    log_nat_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [h ε hε (δ / 2) hγ (by linarith), hlarge, eventually_ge_atTop (2 : ℕ)]
    with n hpower hlargen hn
  intro k hklower hkupper
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hfloor, hceil⟩ := log_nat_bounds (show 0 < n by omega)
  have hshift : 2 * Real.log 2 ≤ δ / 2 * Real.log (n : ℝ) := by
    simpa only [mul_comm (δ / 2)] using (div_le_iff₀ hγ).1 hlargen
  have hleft : δ / 2 * Real.log (n : ℝ) ≤ ((k : ℝ) + 2) * Real.log 2 := by
    calc
      δ / 2 * Real.log (n : ℝ) ≤ δ / 2 * (((Nat.log 2 n : ℝ) + 1) * Real.log 2) :=
        mul_le_mul_of_nonneg_left hceil.le hγ.le
      _ = (δ / 2 * (Nat.log 2 n : ℝ) + δ / 2) * Real.log 2 := by ring
      _ ≤ ((k : ℝ) + 2) * Real.log 2 := by
        apply mul_le_mul_of_nonneg_right _ log_two_pos.le
        nlinarith [mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n))]
  have hright : ((k : ℝ) + 2) * Real.log 2 ≤ (1 - δ / 2) * Real.log (n : ℝ) := by
    calc
      ((k : ℝ) + 2) * Real.log 2 = (k : ℝ) * Real.log 2 + 2 * Real.log 2 := by ring
      _ ≤ ((1 - δ) * (Nat.log 2 n : ℝ)) * Real.log 2 + δ / 2 * Real.log (n : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right hkupper log_two_pos.le) hshift
      _ = (1 - δ) * ((Nat.log 2 n : ℝ) * Real.log 2) + δ / 2 * Real.log (n : ℝ) := by ring
      _ ≤ (1 - δ) * Real.log (n : ℝ) + δ / 2 * Real.log (n : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hfloor (show 0 ≤ 1 - δ by linarith)) le_rfl
      _ = (1 - δ / 2) * Real.log (n : ℝ) := by ring
  have hradius : 0 < radius (k + 1) := by unfold radius; positivity
  apply hpower k
  · apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hnpos _) hradius).1
    rw [Real.log_rpow hnpos, log_radius_succ]
    linarith only [hright]
  · apply (Real.log_le_log_iff hradius (Real.rpow_pos_of_pos hnpos _)).1
    rw [Real.log_rpow hnpos, log_radius_succ]
    linarith only [hleft]

end Favard
