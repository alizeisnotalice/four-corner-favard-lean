import Favard.BlockLaplaceJump
import Favard.BlockLaplaceShell

/-! Matching the logarithmic mesh to the remaining geometric hypotheses. -/
noncomputable section
open Filter Topology Set Finset
namespace Favard

theorem logarithmicLaplaceBlockMesh_squareSize_tendsto :
    Tendsto (fun n : ℕ => (logarithmicLaplaceBlockMesh n).squareSize) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ logarithmicBlockLength_div_tendsto
  · exact Eventually.of_forall fun n => sum_nonneg fun _ _ => sq_nonneg _
  · filter_upwards [eventually_gt_atTop (0:ℕ), logarithmicBlockLength_eventually_pos] with n hn hL
    apply LaplaceBlockMesh.squareSize_le_of_step_le _ hn
    intro i _
    let B := logarithmicLaplaceBlockMesh n
    have h := logarithmicLaplaceBlockMesh_width_le n i
    rw [max_eq_right (Nat.succ_le_of_lt hL)] at h
    have h' : ((B.cut (i+1)-B.cut i : ℕ):ℝ) ≤ (logarithmicBlockLength n:ℝ) := by exact_mod_cast h
    simpa only [Nat.cast_sub (B.mono (Nat.le_succ i))] using h'

theorem blockParameter_shell_bounds {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) {A a t : ℝ}
    (hA : 0 < A) (ha : 0 < a) (ha' : a ≤ 1/4) (hnA : (1+A)/A ≤ (n:ℝ)^3)
    (ht : t ∈ Icc (1/2+a) (1/2+2*a)) :
    ((n:ℝ)^4)⁻¹ ≤ blockParameter n j A (tilt t) ∧
      blockParameter n j A (tilt t) ≤ 2*A/((n:ℝ)*a) := by
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have ht₀ : 0 ≤ t := by linarith [ht.1]
  have ht₁ : t ≤ 1 := by linarith [ht.2]
  have hden : 0 < 1+t := by linarith
  have hp : a/2 ≤ tilt t := (le_div_iff₀ hden).mpr (by
    nlinarith only [ht.1, mul_nonneg ha.le (sub_nonneg.mpr ht₁)])
  have hp₀ : 0 < tilt t := by linarith
  have hp₁ : tilt t ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
  refine ⟨blockParameter_inv_pow_four_le hn hj hA hp₀ hp₁ hnA, ?_⟩
  apply (blockParameter_le hn hj hA hp₀).trans
  apply (div_le_div_iff₀ (mul_pos hn₀ hp₀) (mul_pos hn₀ ha)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg hA.le hn₀.le)]

/-- The third-moment input supplies the jump test on exactly the same
mesh as the delayed block estimates, including the shorter last block. -/
theorem shellLaplaceLaw_of_logarithmic_delayed_and_stepThird (lag : ℕ → ℝ → ℕ → ℕ)
    (hDelayed : delayedBlockMomentControl (fun n _ => logarithmicLaplaceBlockMesh n) lag)
    (hThird : shellStepThirdMoment) : shellLaplaceLaw :=
  shellLaplaceLaw_of_delayed_and_jump hDelayed
    (blockMeshJumpControl_logarithmic_of_shellStepThirdMoment hThird)

end Favard
