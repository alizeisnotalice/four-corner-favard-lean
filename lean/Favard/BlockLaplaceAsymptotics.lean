import Favard.JumpMomentWindow
import Favard.DelayError
import Favard.LocalExponents

/-! Scalar limits for a logarithmic-squared block mesh with a logarithmic delay. -/
noncomputable section
open Filter Topology
namespace Favard

def blockLaplaceDelayTheta (n : ℕ) : ℝ := Real.sqrt (Real.log n)

def blockLaplaceDelayRho (n : ℕ) : ℝ := (n : ℝ)^(-(1/4 : ℝ))

private theorem blockLaplace_theta_sq {n : ℕ} (h : 0 ≤ Real.log n) :
    blockLaplaceDelayTheta n ^ 2 = Real.log n := Real.sq_sqrt h

private theorem tendsto_log_nat : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem tendsto_log_div_nat_rpow {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n : ℕ => Real.log n / (n : ℝ)^β) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.rpow_one] using
    ((isLittleO_log_rpow_rpow_atTop (1:ℝ) hβ).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))

/-- On the polynomial windows the shell width tends to zero and its product
with the depth is eventually at least one. -/
theorem blockLaplace_polynomialShell_numeric {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, (n:ℝ)^(-1+γ) ≤ a → a ≤ (n:ℝ)^(-γ) →
      0 < a ∧ a ≤ 1/4 ∧ 1 ≤ (n:ℝ)*a := by
  have hpow := (tendsto_rpow_neg_atTop hγ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hpow.eventually_lt_const (show (0:ℝ) < 1/4 by norm_num)]
    with n hn hAn
  intro a hlow hupp
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := zero_lt_one.trans_le hn'
  have hlo : (n:ℝ)⁻¹ ≤ a := by
    rw [← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le hn' (by linarith)).trans hlow
  have hna : 1 ≤ (n:ℝ)*a := by
    have h := mul_le_mul_of_nonneg_left hlo hn₀.le
    rwa [mul_inv_cancel₀ hn₀.ne'] at h
  exact ⟨(Real.rpow_pos_of_pos hn₀ _).trans_le hlow, hupp.trans hAn.le, hna⟩

theorem blockLaplace_logarithmic_parameter_eventually :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 1 ≤ blockLaplaceDelayTheta n ∧
      2*delayDepth n ≤ logarithmicBlockLength n ∧ logarithmicBlockLength n ≤ n := by
  let K : ℝ := 1920/Real.log 4 + 2/Real.log 2
  have hK : 0 < K := by dsimp [K]; positivity
  filter_upwards [eventually_ge_atTop (2:ℕ), tendsto_log_nat.eventually_ge_atTop (max 1 (2*K)),
    logarithmicBlockLength_div_tendsto.eventually_lt_const (show (0:ℝ) < 1 by norm_num)]
    with n hn hlog hL
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog₁ : 1 ≤ Real.log n := (le_max_left _ _).trans hlog
  have hlogK : 2*K ≤ Real.log n := (le_max_right _ _).trans hlog
  refine ⟨hn, ?_, ?_, ?_⟩
  · unfold blockLaplaceDelayTheta
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by simpa using hlog₁)
  · have hd := delayDepth_bound hn
    have hprod := mul_le_mul_of_nonneg_right hlogK (show 0 ≤ Real.log n by linarith)
    have h := (show 2*(delayDepth n:ℝ) ≤ (Real.log n)^2 by dsimp [K] at hprod; nlinarith only [hd,hprod])
    have h' := h.trans (Nat.le_ceil _)
    exact_mod_cast h'
  · have hh : (logarithmicBlockLength n:ℝ) ≤ n := by simpa only [one_mul] using ((div_lt_iff₀ hn').mp hL).le
    exact_mod_cast hh

/-- The two geometric errors both fit the inverse sixth-power majorant at
`delayDepth n`. -/
theorem blockLaplace_geometric_decay (n : ℕ) (hn : 0 < n) :
    localScaleDecay (delayDepth n) ≤ ((n:ℝ)^6)⁻¹ ∧
      ((4:ℝ)^delayDepth n)⁻¹ ≤ ((n:ℝ)^6)⁻¹ := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hSix : localScaleDecay (delayDepth n) ≤ ((n:ℝ)^6)⁻¹ := by
    dsimp only [localScaleDecay]
    apply (delayDepth_decay n).trans
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hn'.le (by linarith) 6)
  refine ⟨hSix, ?_⟩
  apply le_trans _ hSix
  unfold localScaleDecay
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [Nat.cast_nonneg (α := ℝ) (delayDepth n)]

private theorem blockLaplace_theta_inv_tendsto :
    Tendsto (fun n : ℕ => (blockLaplaceDelayTheta n)⁻¹) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num)).comp tendsto_log_nat
  apply h.congr'
  filter_upwards [tendsto_log_nat.eventually_ge_atTop 0] with n hn
  change (Real.log n)^(-(1/2:ℝ)) = (Real.sqrt (Real.log n))⁻¹
  rw [Real.sqrt_eq_rpow, Real.rpow_neg hn]

private theorem blockLaplace_theta_delay_div_tendsto :
    Tendsto (fun n : ℕ => blockLaplaceDelayTheta n * (delayDepth n:ℝ) /
      (logarithmicBlockLength n:ℝ)) atTop (𝓝 0) := by
  let K : ℝ := 1920/Real.log 4 + 2/Real.log 2
  have hK : 0 < K := by dsimp [K]; positivity
  have h := blockLaplace_theta_inv_tendsto.const_mul K
  rw [mul_zero] at h
  apply squeeze_zero' _ _ h
  · exact Eventually.of_forall (fun n => by unfold blockLaplaceDelayTheta; positivity)
  · filter_upwards [eventually_ge_atTop (2:ℕ), tendsto_log_nat.eventually_ge_atTop 1] with n hn hlog
    let z := Real.log n
    let θ := blockLaplaceDelayTheta n
    have hz : 0 < z := by dsimp [z]; linarith
    have hθ : 0 < θ := Real.sqrt_pos.mpr hz
    have hθsq : θ^2 = z := blockLaplace_theta_sq hz.le
    have hd : (delayDepth n:ℝ) ≤ K*z := (le_add_of_nonneg_right zero_le_one).trans (delayDepth_bound hn)
    have hL : z^2 ≤ (logarithmicBlockLength n:ℝ) := Nat.le_ceil _
    change θ*(delayDepth n:ℝ)/(logarithmicBlockLength n:ℝ) ≤ K*θ⁻¹
    calc
      _ ≤ (θ*(K*z))/(z^2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hL |>.trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd hθ.le) (by positivity))
      _ = _ := by rw [← hθsq]; field_simp

private theorem blockLaplace_rho_tendsto : Tendsto blockLaplaceDelayRho atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/4 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem blockLaplace_delay_over_nrho_tendsto :
    Tendsto (fun n : ℕ => (delayDepth n:ℝ)/((n:ℝ)*blockLaplaceDelayRho n)) atTop (𝓝 0) := by
  let K : ℝ := 1920/Real.log 4 + 2/Real.log 2
  have hK : 0 < K := by dsimp [K]; positivity
  have h := (tendsto_log_div_nat_rpow (β := 3/4) (by norm_num)).const_mul K
  rw [mul_zero] at h
  apply squeeze_zero' _ _ h
  · exact Eventually.of_forall (fun n => by unfold blockLaplaceDelayRho; positivity)
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hid : (n:ℝ)*blockLaplaceDelayRho n = (n:ℝ)^(3/4:ℝ) := by
      unfold blockLaplaceDelayRho
      calc
        _ = (n:ℝ)^(1:ℝ)*(n:ℝ)^(-(1/4:ℝ)) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hn']; congr 1; norm_num
    rw [hid, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hn'.le _)
    have hd := delayDepth_bound hn
    dsimp [K]
    linarith only [hd]

/-- These six quantities control, respectively, the first block, the delayed
Young term, the ordinary Young term, the mixed delayed term, the energy term,
and the geometric and polynomial remainders. -/
def blockLaplaceScalarDecay (n : ℕ) : ℝ :=
  (logarithmicBlockLength n:ℝ)/(n:ℝ) +
  blockLaplaceDelayTheta n*(delayDepth n:ℝ)/(logarithmicBlockLength n:ℝ) +
  (blockLaplaceDelayTheta n)⁻¹ +
  (delayDepth n:ℝ)/((n:ℝ)*blockLaplaceDelayRho n) +
  blockLaplaceDelayRho n + (n:ℝ)⁻¹

theorem blockLaplaceScalarDecay_nonneg (n : ℕ) : 0 ≤ blockLaplaceScalarDecay n := by
  unfold blockLaplaceScalarDecay blockLaplaceDelayTheta blockLaplaceDelayRho
  positivity

theorem blockLaplaceScalarDecay_tendsto : Tendsto blockLaplaceScalarDecay atTop (𝓝 0) := by
  unfold blockLaplaceScalarDecay
  simpa only [zero_add] using
    ((((logarithmicBlockLength_div_tendsto.add blockLaplace_theta_delay_div_tendsto).add
      blockLaplace_theta_inv_tendsto).add blockLaplace_delay_over_nrho_tendsto).add
      blockLaplace_rho_tendsto).add tendsto_inv_atTop_nhds_zero_nat

end Favard
