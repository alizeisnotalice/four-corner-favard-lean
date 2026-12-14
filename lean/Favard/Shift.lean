import Favard.Band

open Filter Topology Set

namespace Favard

private theorem weight_continuous : Continuous weight := by
  unfold weight
  have hbase : Continuous (fun t : ℝ => 1 + t ^ 2) := by fun_prop
  exact hbase.rpow_const (fun t => .inl (by positivity))

private theorem directWeight_continuous (l : ℕ) : Continuous (directWeight l) := by
  unfold directWeight
  exact weight_continuous.comp (by fun_prop)

private theorem reflectedWeight_continuousOn (l : ℕ) :
    ContinuousOn (reflectedWeight l) (Icc (1 / 2) 1) := by
  have hpos {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) : 0 < t :=
    lt_of_lt_of_le (by norm_num) ht.1
  have hlinear : Continuous (fun t : ℝ => 4 * t) := by fun_prop
  have hpow : Continuous (fun t : ℝ => 8 * t ^ 3) := by fun_prop
  have hrecip : ContinuousOn (fun t : ℝ => 1 / (4 * t)) (Icc (1 / 2) 1) :=
    continuousOn_const.div hlinear.continuousOn
      (fun t ht => (mul_pos (by norm_num : 0 < (4 : ℝ)) (hpos ht)).ne')
  exact ((directWeight_continuous l).comp_continuousOn hrecip).div hpow.continuousOn
    (fun t ht => (mul_pos (by norm_num : 0 < (8 : ℝ)) (pow_pos (hpos ht) 3)).ne')

private theorem tendsto_normalized_shift {a : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ) * a n / Real.log n) atTop (𝓝 L)) (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) * a (n - k) / Real.log n) atTop (𝓝 L) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hshift : Tendsto (fun n : ℕ => ((n - k : ℕ) : ℝ)) atTop atTop :=
    hnat.comp (tendsto_sub_atTop_nat k)
  have hdiff : Tendsto
      (fun n : ℕ => Real.log ↑(n - k) - Real.log (n : ℝ)) atTop (𝓝 0) := by
    refine ((Real.tendsto_log_comp_add_sub_log (-(k : ℝ))).comp hnat).congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    change Real.log ((n : ℝ) + -(k : ℝ)) - Real.log (n : ℝ) =
      Real.log ↑(n - k) - Real.log (n : ℝ)
    simp only [Nat.cast_sub hn, sub_eq_add_neg]
  have hlog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hnat
  have hlogratio : Tendsto
      (fun n : ℕ => Real.log ↑(n - k) / Real.log (n : ℝ)) atTop (𝓝 1) := by
    have ht := (hdiff.div_atTop hlog_atTop).add_const (1 : ℝ)
    rw [zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    change (Real.log ↑(n - k) - Real.log (n : ℝ)) / Real.log (n : ℝ) + 1 =
      Real.log ↑(n - k) / Real.log (n : ℝ)
    rw [sub_div, div_self (Real.log_pos hn').ne', sub_add_cancel]
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) / ↑(n - k)) atTop (𝓝 1) := by
    have hk : Tendsto (fun n : ℕ => (k : ℝ) / ↑(n - k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hshift
    have ht := hk.const_add (1 : ℝ)
    rw [add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have hkn : k ≤ n := by omega
    have hden : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - k ≠ 0 by omega)
    change 1 + (k : ℝ) / ↑(n - k) = (n : ℝ) / ↑(n - k)
    rw [one_add_div hden, Nat.cast_sub hkn, sub_add_cancel]
  have hprod := (hratio.mul hlogratio).mul (h.comp (tendsto_sub_atTop_nat k))
  rw [one_mul, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (k + 2)] with n hn
  have hnk : (1 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (show 1 < n - k by omega)
  have hshift_pos : 0 < ((n - k : ℕ) : ℝ) := zero_lt_one.trans hnk
  change (n : ℝ) / ↑(n - k) * (Real.log ↑(n - k) / Real.log (n : ℝ)) *
    (↑(n - k) * a (n - k) / Real.log ↑(n - k)) = (n : ℝ) * a (n - k) / Real.log (n : ℝ)
  field_simp [hshift_pos.ne', (Real.log_pos hnk).ne']

theorem foldTerm_limit (h : Concentration) (l : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) * foldTerm n l / Real.log n) atTop
      (𝓝 (9 / 2 * weight ((1 / 4 : ℝ) ^ l / 2))) := by
  have hdir := tendsto_normalized_shift
    (h (directWeight l) (directWeight_continuous l).continuousOn) l
  have href := tendsto_normalized_shift
    (h (reflectedWeight l) (reflectedWeight_continuousOn l)) (l + 1)
  have hendpoint : reflectedWeight l (1 / 2) = directWeight l (1 / 2) := by
    norm_num [reflectedWeight]
  have hvalue : 9 / 4 * directWeight l (1 / 2) + 9 / 4 * reflectedWeight l (1 / 2) =
      9 / 2 * weight ((1 / 4 : ℝ) ^ l / 2) := by
    rw [hendpoint, directWeight, div_eq_mul_one_div ((1 / 4 : ℝ) ^ l) 2]
    ring
  rw [← hvalue]
  convert hdir.add href using 1
  funext n
  simp [foldTerm, mul_add, add_div, Nat.sub_sub]

end Favard
