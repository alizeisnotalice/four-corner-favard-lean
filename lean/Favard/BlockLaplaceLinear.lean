import Favard.BlockLaplaceInputs
import Favard.BlockVarianceFirst

/-! The linear term of the block Laplace estimate. A spatial cutoff lets
the same prefix coupling used for the variance estimate control this term. -/

noncomputable section
open MeasureTheory Set Filter
open scoped NNReal

namespace Favard

set_option maxHeartbeats 650000 in
/-- A finite estimate for the actual signed linear term. The two Young
parameters balance the delayed variance and the wall volume, respectively. -/
theorem blockLinear_le_cutoff (u L d : ℕ) (hd : 2*d ≤ u) {t q θ κ : ℝ}
    (ht : 0 ≤ t) (hq : 0 ≤ q) (hθ : 0 < θ) (hκ : 0 < κ) :
    |blockLinear u (u+L) t q| ≤
      q*((θ*blockJumpSquare u (u-2*d) t + θ⁻¹*blockJumpSquare (u+L) u t)/2) +
      ((4:ℝ)^d)⁻¹ + (κ*(4*((4:ℝ)^d)⁻¹)+κ⁻¹*blockJumpSquare (u+L) u t)/2 := by
  let j := u-2*d
  let A : ℝ≥0 := (4:ℝ≥0)^(u-d)
  let χ := blockWallCut j t A
  let T := blockCountChange j u t
  let U := blockCountChange u (u+L) t
  let f (s : ℕ) (x : ℝ) := Real.exp (-q*Z s t x)
  let g := blockDelayedTest u d t q
  let I (s : ℕ) := ∫ x, f s x * U x
  let J := ∫ x, g x * U x
  let δ := ((4:ℝ)^d)⁻¹
  have hUi : Integrable U := integrable_blockCountChange _ _ _
  have hI (s : ℕ) : Integrable (fun x => f s x * U x) :=
    blockVariance_integrable_expWeight hUi s t hq
  have hJ : Integrable (fun x => g x * U x) :=
    blockVariance_integrable_cutWeight hUi u d t hq
  have hTU : Integrable (fun x => T x*U x) :=
    (integrable_blockCountChange j u t).mul_bdd hUi.aestronglyMeasurable
      (Eventually.of_forall (blockCountChange_abs _ _ t))
  have hDelay : |I u-I j| ≤
      q*((θ*blockJumpSquare u j t + θ⁻¹*blockJumpSquare (u+L) u t)/2) := by
    unfold I
    rw [← integral_sub (hI u) (hI j)]
    apply abs_integral_le_integral_abs.trans
    calc
      _ ≤ ∫ x, q*|T x*U x| := by
        apply integral_mono ((hI u).sub (hI j)).abs (hTU.abs.const_mul q)
        intro x
        have h := blockExpWeight_sub hq (Z_nonneg u t x) (Z_nonneg j t x)
        change |f u x-f j x| ≤ q*|T x| at h
        change |f u x*U x-f j x*U x| ≤ q*|T x*U x|
        rw [← sub_mul, abs_mul, abs_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (blockIntegral_young (integrable_blockChangeSq j u t)
          (integrable_blockChangeSq u (u+L) t) hθ) hq
  have hCouple : |J| ≤ δ := by
    obtain ⟨hcap,hLip⟩ := blockDelayedTest_bounds u d (t := t) hq
    have hb x : |g x| ≤ 1 := by rw [abs_of_nonneg (hcap x).1]; exact (hcap x).2
    have h := blockDensity_coupling ht u L 0 hLip hb
    rw [Nat.add_comm L u, Nat.zero_add] at h
    have hScale : (A:ℝ)/(4:ℝ)^u = δ := by
      change (4:ℝ)^(u-d)/(4:ℝ)^u = ((4:ℝ)^d)⁻¹
      have he : (4:ℝ)^u = (4:ℝ)^(u-d)*(4:ℝ)^d := by
        rw [← pow_add, Nat.sub_add_cancel (show d ≤ u by omega)]
      rw [he]
      field_simp
    have h₁ := blockVariance_integrable_cutWeight (integrable_Z (u+L) t) u d t hq
    have h₂ := blockVariance_integrable_cutWeight (integrable_Z u t) u d t hq
    dsimp only [J, U, blockCountChange]
    simp_rw [mul_sub]
    rw [integral_sub h₁ h₂]
    exact h.trans_eq hScale
  have hWall : |I j-J| ≤ (κ*(4*δ)+κ⁻¹*blockJumpSquare (u+L) u t)/2 := by
    obtain ⟨hi, hv⟩ := blockWallLoss_sq j t A (by dsimp [A]; positivity)
    have hv' : (∫ x, (1-χ x)^2) ≤ 4*δ := by
      simpa only [j, A, χ, δ, NNReal.coe_pow, NNReal.coe_ofNat, blockWallLoss_scale u d hd] using hv
    have hwU : Integrable (fun x => (1-χ x)*U x) :=
      hUi.bdd_mul ((measurable_const.sub (blockWallCut_lipschitz j t A).continuous.measurable).aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          obtain ⟨h₀,h₁⟩ := blockWallCut_mem j t A x
          change ‖1-χ x‖ ≤ 1
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h₁)]
          exact sub_le_self _ h₀)
    dsimp only [I, J]
    rw [← integral_sub (hI j) hJ]
    apply abs_integral_le_integral_abs.trans
    calc
      _ ≤ ∫ x, |(1-χ x)*U x| := by
        apply integral_mono ((hI j).sub hJ).abs hwU.abs
        intro x
        change |f j x*U x-g x*U x| ≤ |(1-χ x)*U x|
        have hEq : f j x * U x - g x * U x = f j x * ((1-χ x)*U x) := by
          dsimp [f, g, χ, A, j, blockDelayedTest, blockWallTest]
          ring
        rw [hEq, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (blockExpWeight_le_one hq (Z_nonneg j t x))
      _ ≤ _ := (blockIntegral_young hi (integrable_blockChangeSq u (u+L) t) hκ).trans
        (div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hv' hκ.le) le_rfl) (by norm_num))
  have hsum : |I u| ≤ |I u-I j|+|I j-J|+|J| := by
    calc
      _ = |((I u-I j)+(I j-J))+J| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  change |I u| ≤ _
  exact hsum.trans ((add_le_add (add_le_add hDelay hWall) hCouple).trans_eq (by dsimp [δ,j]; ring))

/-- Angular integration of the signed linear term using the two actual
unweighted block second moments. The input moment bounds use unnormalized
angular integrals. -/
theorem blockLinear_shell_bound (u L d : ℕ) (hd : 2*d ≤ u) {a Q θ κ D W : ℝ}
    (ha : 0 < a) (hQ : 0 ≤ Q) (hθ : 0 < θ) (hκ : 0 < κ)
    (q : ℝ → ℝ) (hq : ∀ t ∈ Icc (1/2+a) (1/2+2*a), 0 ≤ q t ∧ q t ≤ Q)
    (hDi : IntervalIntegrable (blockJumpSquare u (u-2*d)) volume (1/2+a) (1/2+2*a))
    (hWi : IntervalIntegrable (blockJumpSquare (u+L) u) volume (1/2+a) (1/2+2*a))
    (hD : (∫ t in (1/2+a)..(1/2+2*a), blockJumpSquare u (u-2*d) t) ≤ D)
    (hW : (∫ t in (1/2+a)..(1/2+2*a), blockJumpSquare (u+L) u t) ≤ W) :
    blockShellBound 1 a (fun t => Q*|blockLinear u (u+L) t (q t)|)
      (Q^2*θ/2*D + (Q^2*θ⁻¹/2+Q*κ⁻¹/2)*W + (Q+2*Q*κ)*((4:ℝ)^d)⁻¹*a) := by
  let cD := Q^2*θ/2
  let cW := Q^2*θ⁻¹/2+Q*κ⁻¹/2
  let c₀ := (Q+2*Q*κ)*((4:ℝ)^d)⁻¹
  have hDi' := hDi.const_mul cD
  have hWi' := hWi.const_mul cW
  refine ⟨fun t => cD*blockJumpSquare u (u-2*d) t+cW*blockJumpSquare (u+L) u t+c₀,
    (hDi'.add hWi').add intervalIntegrable_const, ?_, ?_⟩
  · intro t ht
    dsimp only
    have htn : 0 ≤ t := by linarith [ht.1]
    obtain ⟨hq₀,hqQ⟩ := hq t ht
    have h := blockLinear_le_cutoff u L d hd htn hq₀ hθ hκ
    have hD₀ : 0 ≤ blockJumpSquare u (u-2*d) t := integral_nonneg (fun _ => sq_nonneg _)
    have hW₀ : 0 ≤ blockJumpSquare (u+L) u t := integral_nonneg (fun _ => sq_nonneg _)
    have hm := mul_le_mul_of_nonneg_right hqQ (show 0 ≤
      (θ*blockJumpSquare u (u-2*d) t+θ⁻¹*blockJumpSquare (u+L) u t)/2 by positivity)
    refine (mul_le_mul_of_nonneg_left h hQ).trans ?_
    calc
      _ ≤ Q*(Q*((θ*blockJumpSquare u (u-2*d) t + θ⁻¹*blockJumpSquare (u+L) u t)/2) +
        ((4:ℝ)^d)⁻¹ + (κ*(4*((4:ℝ)^d)⁻¹)+κ⁻¹*blockJumpSquare (u+L) u t)/2) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hm le_rfl) le_rfl) hQ
      _ = _ := by dsimp [cD,cW,c₀]; ring
  · simp only [Nat.cast_one,one_mul]
    rw [intervalIntegral.integral_add (hDi'.add hWi') intervalIntegrable_const,
      intervalIntegral.integral_add hDi' hWi', intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    change cD*_+cW*_+_*c₀ ≤ cD*D+cW*W+c₀*a
    linarith only [mul_le_mul_of_nonneg_left hD (show 0 ≤ cD by dsimp [cD]; positivity),
      mul_le_mul_of_nonneg_left hW (show 0 ≤ cW by dsimp [cW]; positivity)]

end Favard
