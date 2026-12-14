import Favard.JumpMoment

/-! The logarithmic block test (3) on polynomial windows follows from
the angularly averaged one-step third absolute moment (1). -/

noncomputable section
open MeasureTheory Filter Topology
open scoped BigOperators
namespace Favard

def logarithmicBlockLength (n : ℕ) : ℕ := ⌈(Real.log n)^2⌉₊

/-- Equation (1) of the signed-triples argument, uniformly over the shell
and the one-step starting depth. -/
def shellStepThirdMoment : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1/2 →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ a : ℝ,
      (n : ℝ)^(-1+γ) ≤ a → a ≤ (n : ℝ)^(-γ) → ∀ i < n,
        jumpShellMean a (fun t x => |blockJump i 1 t x|^3) ≤ C*(a+(i : ℝ)*a^3)

def logarithmicBlockTestValue (n : ℕ) (a ε : ℝ) : ℝ :=
  let L := logarithmicBlockLength n
  (∑ j ∈ Finset.range (n/L), jumpShellMean a (blockJumpTail (j*L) L (ε*(n : ℝ)*a))) /
    ((n : ℝ)*a)

/-- The block Lindeberg test (3), with a common logarithmic block length. -/
def logarithmicBlockJumpTest : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1/2 → ∀ ε η : ℝ, 0 < ε → 0 < η →
    ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, (n : ℝ)^(-1+γ) ≤ a → a ≤ (n : ℝ)^(-γ) →
      logarithmicBlockTestValue n a ε ≤ η

theorem logarithmicBlockLength_sq_le (n : ℕ) (hn : 1 ≤ Real.log n) :
    (logarithmicBlockLength n : ℝ)^2 ≤ 4*(Real.log n)^4 := by
  have h := Nat.ceil_lt_add_one (sq_nonneg (Real.log n))
  have h' : (logarithmicBlockLength n : ℝ) ≤ 2*(Real.log n)^2 := by
    dsimp [logarithmicBlockLength]
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ Real.log n+1 by linarith)]
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (logarithmicBlockLength n)) h' 2
  nlinarith only [hh]

theorem logarithmicBlockLength_eventually_pos : ∀ᶠ n : ℕ in atTop, 0 < logarithmicBlockLength n := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop 1] with n hn
  change 1 ≤ Real.log n at hn
  exact Nat.one_le_ceil_iff.mpr (by positivity : 0 < (Real.log n)^2)

/-- The selected lengths satisfy \(\log n = o(L_n)\). -/
theorem log_div_logarithmicBlockLength_tendsto :
    Tendsto (fun n : ℕ => Real.log n/(logarithmicBlockLength n : ℝ)) atTop (𝓝 0) := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply squeeze_zero' _ _ (tendsto_inv_atTop_zero.comp h)
  · filter_upwards [h.eventually_ge_atTop 1] with n hn
    change 1 ≤ Real.log n at hn
    exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  · filter_upwards [h.eventually_ge_atTop 1] with n hn
    change 1 ≤ Real.log n at hn
    have hp : 0 < Real.log n := by linarith
    have hh : (Real.log n)^2 ≤ (logarithmicBlockLength n : ℝ) := Nat.le_ceil _
    have hL : 0 < (logarithmicBlockLength n : ℝ) := (sq_pos_of_pos hp).trans_le hh
    change Real.log n/(logarithmicBlockLength n : ℝ) ≤ (Real.log n)⁻¹
    rw [← one_div]
    exact (div_le_div_iff₀ hL hp).mpr (by simpa [pow_two] using hh)

/-- The selected lengths satisfy \(L_n = o(n)\). -/
theorem logarithmicBlockLength_div_tendsto :
    Tendsto (fun n : ℕ => (logarithmicBlockLength n : ℝ)/(n : ℝ)) atTop (𝓝 0) := by
  have hrat := (isLittleO_log_rpow_rpow_atTop 2 (show 0 < (1:ℝ) by norm_num)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hrat' : Tendsto (fun n : ℕ => (Real.log n)^2/(n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, show (2:ℝ) = (2:ℕ) by norm_num, Real.rpow_natCast, Real.rpow_one]
      using hrat
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hsum := hrat'.add hinv
  rw [zero_add] at hsum
  apply squeeze_zero' _ _ hsum
  · exact Eventually.of_forall (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · filter_upwards with n
    rw [← one_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact (Nat.ceil_lt_add_one (sq_nonneg (Real.log n))).le

/-- A bound uniform in the shell by a multiple of ((log n)^4 n^{-gamma}). -/
theorem logarithmicBlockJumpTest_of_shellStepThirdMoment (h : shellStepThirdMoment) :
    logarithmicBlockJumpTest := by
  intro γ hγ hγ' ε η hε hη
  obtain ⟨C, hC, hT⟩ := h γ hγ hγ'
  have hnlarge := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hnlarge
  have hrat := (isLittleO_log_rpow_rpow_atTop 4 hγ).tendsto_div_nhds_zero.comp hnlarge
  have hK : 0 < η/(8*(C/ε)) := by positivity
  filter_upwards [eventually_gt_atTop (0:ℕ), hlog.eventually_ge_atTop 1,
    hrat.eventually_lt_const hK, hT] with n hn hnlog hnlim hnT
  change 1 ≤ Real.log n at hnlog
  change (Real.log n)^(4:ℝ)/(n:ℝ)^γ < η/(8*(C/ε)) at hnlim
  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] at hnlim
  intro a hal hau
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ha : 0 < a := (Real.rpow_pos_of_pos hn' _).trans_le hal
  have hnid : (n : ℝ)*(n : ℝ)^(-1+γ) = (n : ℝ)^γ := by
    calc
      (n : ℝ)*(n : ℝ)^(-1+γ) = (n : ℝ)^(1:ℝ)*(n : ℝ)^(-1+γ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hn']; congr 1; ring
  have hna : (n : ℝ)^γ ≤ (n : ℝ)*a := by
    rw [← hnid]
    exact mul_le_mul_of_nonneg_left hal hn'.le
  have hInv : 1/((n : ℝ)*a) ≤ (n : ℝ)^(-γ) := by
    rw [Real.rpow_neg hn'.le, ← one_div]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn' _) hna
  have hbound := sum_blockJumpTail_le_of_stepThird (L := logarithmicBlockLength n)
    hn ha hε hC.le (hnT a hal hau)
  unfold logarithmicBlockTestValue
  refine hbound.trans ?_
  have hsum : 1/((n : ℝ)*a)+a ≤ 2*(n : ℝ)^(-γ) := by linarith
  calc
    _ ≤ (C/ε)*(4*(Real.log n)^4)*(2*(n : ℝ)^(-γ)) := by
      gcongr
      exact logarithmicBlockLength_sq_le n hnlog
    _ = (8*(C/ε))*((Real.log n)^4/(n : ℝ)^γ) := by
      rw [Real.rpow_neg hn'.le]
      ring
    _ ≤ η := by
      have hh := (lt_div_iff₀ (show 0 < 8*(C/ε) by positivity)).mp hnlim
      linarith only [hh]

end Favard
