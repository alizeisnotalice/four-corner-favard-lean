import Favard.FromBand
import Favard.ShellIndex
import Favard.ShellMean
import Favard.ShellTail
import Favard.ShellTel

/-! Passage from the three separate estimates (2), (3), (4) in the coefficient
note to both public conclusions. Truncating the shell heights gives bounded
Cesàro means. The excess is controlled by a summable geometric sequence. -/
noncomputable section
open Filter Topology
namespace Favard

theorem band_mass_of_shells (hu : shellUpper) (he : exteriorVanishing)
    (hi : shellInterior) :
    Tendsto (fun n : ℕ => (n:ℝ) * band n (fun _ => 1) / Real.log n) atTop (𝓝 (9/4)) := by
  obtain ⟨B,hB,ht⟩ := shell_tail hu he continuous_slopeLength slopeLength_pos
  have hm := shell_mean hi (shell_nonneg slopeLength_pos) hB
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n : ℕ => ((n:ℝ) * band n (fun _ => 1) -
      ∑ k ∈ Finset.range (Nat.log 2 n), shell n k) / Real.log n) atTop (𝓝 0) := by
    have hb : Tendsto (fun n : ℕ => (2:ℝ) / Real.log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hlog.eventually (eventually_ge_atTop 0)] with n hn
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hn]
    exact div_le_div_of_nonneg_right (shell_remainder continuous_slopeLength slopeLength_pos
      (fun j _ h => slopeLength_le j h) n) hn
  have h := ((hm.mul log_two_ratio).add ht).add hr
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [add_zero, add_zero, show 9/4 * Real.log 2 * (1/Real.log 2) = 9/4 by field_simp] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hn' : (Nat.log 2 n : ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.log_pos (by decide : 1 < 2) hn).ne'
  rw [Finset.sum_sub_distrib, div_mul_div_cancel₀ hn']
  ring

/-- A conditional theorem. All three estimates concern the actual finite
approximants and are still obligations, not axioms of this project. -/
theorem results_of_shells (hu : shellUpper) (he : exteriorVanishing)
    (hi : shellInterior) : OrderStatement ∧ LimitStatement :=
  results_of_band_mass (band_mass_of_shells hu he hi) he

end Favard
