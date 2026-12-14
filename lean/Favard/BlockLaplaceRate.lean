import Favard.BlockVarianceRate

/-! Uniform rate replacement over the polynomial shell window. -/
noncomputable section
open MeasureTheory Filter Topology
namespace Favard

set_option maxHeartbeats 400000 in
/-- The angular mean of the absolute rate defect is o(a), uniformly
over the polynomial shell window. The Lean statement uses unnormalized
angular integrals. -/
theorem blockVarianceRate_power_window {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    ∀ᶠ n : ℝ in atTop, ∀ a : ℝ, n^(-1+γ) ≤ a → a ≤ n^(-γ) →
      (∫ t in (1/2+a)..(1/2+2*a), |limitingRate t-tilt t|) ≤ ε*a^2 := by
  let ρ := densityRatio
  let C := (4*variationConstant)/(1-ρ)
  let δ := -Real.log ρ
  let K := 3/δ
  let σ := min (1/48) (ε/(192*Real.exp 1))
  have hρ : 0 < ρ := densityRatio_mem.1
  have hρ' : ρ < 1 := densityRatio_mem.2
  have hc₀ := variationConstant_pos
  have hC : 0 < C := div_pos (by positivity) (sub_pos.mpr hρ')
  have hlogρ : Real.log ρ < 0 := Real.log_neg hρ hρ'
  have hδ : 0 < δ := neg_pos.mpr hlogρ
  have hK : 0 < K := div_pos (by norm_num) hδ
  have hσ : 0 < σ := lt_min (by norm_num) (by positivity)
  have hlog : Tendsto (fun n : ℝ => Real.log n/n^γ) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using (isLittleO_log_rpow_rpow_atTop (1:ℝ) hγ).tendsto_div_nhds_zero
  have hpow := tendsto_rpow_neg_atTop hγ
  have hslow : Tendsto (fun n : ℝ => K*(Real.log n/n^γ)+n^(-γ)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using (hlog.const_mul K).add hpow
  filter_upwards [eventually_ge_atTop (1:ℝ), hslow.eventually_lt_const hσ,
    hpow.eventually_lt_const (show 0 < (1/48:ℝ) by norm_num),
    tendsto_inv_atTop_zero.eventually_lt_const (show 0 < ε/(2*C) by positivity)] with n hn hs hnhi hninv
  intro a hal hau
  let m : ℕ := ⌈K*Real.log n⌉₊
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have ha : 0 < a := (Real.rpow_pos_of_pos hn₀ _).trans_le hal
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn
  have hmlo : K*Real.log n ≤ (m:ℝ) := Nat.le_ceil _
  have hmhi : (m:ℝ) ≤ K*Real.log n+1 := (Nat.ceil_lt_add_one (mul_nonneg hK.le hlogn)).le
  have hslow' : a*(m:ℝ) ≤ σ := by
    calc
      _ ≤ n^(-γ)*(K*Real.log n+1) :=
        mul_le_mul hau hmhi (Nat.cast_nonneg _) (Real.rpow_nonneg hn₀.le _)
      _ = K*(Real.log n/n^γ)+n^(-γ) := by rw [Real.rpow_neg hn₀.le]; ring
      _ ≤ σ := hs.le
  have hm : 48*a*(m:ℝ) ≤ 1 := by
    have h := hslow'.trans (min_le_left (1/48:ℝ) _)
    linarith only [h]
  have hdecay : ρ^m ≤ n^(-3:ℝ) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hρ, Real.rpow_def_of_pos hn₀]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ Real.log ρ*(K*Real.log n) := mul_le_mul_of_nonpos_left hmlo hlogρ.le
      _ = Real.log n*(-3) := by
        dsimp [K,δ]
        field_simp [ne_of_lt hlogρ]
  have hInv : n⁻¹ ≤ a := by
    rw [← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le hn (by linarith)).trans hal
  have hdecay' : ρ^m ≤ n⁻¹*a^2 := by
    refine hdecay.trans ?_
    rw [show n^(-3:ℝ) = (n⁻¹)^3 by
      calc
        _ = n^((-1:ℝ)*(3:ℕ)) := by norm_num
        _ = _ := by rw [Real.rpow_mul_natCast hn₀.le, Real.rpow_neg_one], pow_succ]
    simpa only [mul_comm n⁻¹ (a^2)] using
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr hn₀.le) hInv 2) (inv_nonneg.mpr hn₀.le)
  have hfirst : 96*a^3*(m:ℝ)*Real.exp 1 ≤ ε/2*a^2 := by
    have h := (le_div_iff₀ (show 0 < 192*Real.exp 1 by positivity)).mp
      (hslow'.trans (min_le_right (1/48:ℝ) _))
    nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg a)]
  have hsecond : C*ρ^m ≤ ε/2*a^2 := by
    have h := (lt_div_iff₀ (show 0 < 2*C by positivity)).mp hninv
    have hg := mul_le_mul_of_nonneg_left hdecay' hC.le
    nlinarith only [hg,mul_le_mul_of_nonneg_right h.le (sq_nonneg a)]
  have h := blockVarianceRate_shell m ha (hau.trans hnhi.le) hm
  refine h.trans ?_
  change 96*a^3*(m:ℝ)*Real.exp 1+C*ρ^m ≤ ε*a^2
  linarith only [hfirst,hsecond]

end Favard
