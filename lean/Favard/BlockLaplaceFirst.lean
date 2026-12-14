import Favard.BlockLaplaceInputs
import Favard.SignedChangeCovariance

/-! The exceptional first block uses only conservation of mass and the
unconditional shell energy estimate. -/
noncomputable section
open MeasureTheory Set Finset Filter
namespace Favard

private theorem blockChange_off_unit (v u : ℕ) {t x : ℝ} (ht : 0 ≤ t)
    (hx : x ∉ Icc (0:ℝ) 1) : blockMultiplicityChange v u t x = 0 := by
  have h j : Z j t x = 0 := le_antisymm
    (le_of_not_gt (fun h' => hx (Z_pos_subset j ht h'))) (Z_nonneg j t x)
  simp [blockMultiplicityChange,h]

theorem blockLinear_zero (v : ℕ) {t : ℝ} (ht : 0 ≤ t) (q : ℝ) :
    blockLinear 0 v t q = 0 := by
  have he x : Real.exp (-q*Z 0 t x)*blockMultiplicityChange v 0 t x =
      Real.exp (-q)*blockMultiplicityChange v 0 t x := by
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · simp [Z,hx]
    · simp [blockChange_off_unit v 0 ht hx]
  unfold blockLinear
  simp_rw [he,integral_const_mul]
  unfold blockMultiplicityChange
  rw [integral_sub (integrable_Z _ _) (integrable_Z _ _),integral_Z, integral_Z, sub_self,mul_zero]

theorem blockDelayedSquare_zero (v : ℕ) {t : ℝ} (ht : 0 ≤ t) (q : ℝ) :
    blockDelayedSquare 0 0 v t q = Real.exp (-q)*(energy v t-1) := by
  have he x : Real.exp (-q*Z 0 t x)*(blockMultiplicityChange v 0 t x)^2 =
      Real.exp (-q)*(blockMultiplicityChange v 0 t x)^2 := by
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · simp [Z,hx]
    · simp [blockChange_off_unit v 0 ht hx]
  unfold blockDelayedSquare
  simp_rw [he,integral_const_mul]
  exact congrArg _ (change_from_zero_variance v ht)

theorem blockGFirst_zero (t q : ℝ) : blockGFirst 0 t q = Real.exp (-q) := by
  have he x : Z 0 t x*Real.exp (-q*Z 0 t x) = Real.exp (-q)*Z 0 t x := by
    by_cases hx : x ∈ Icc (0:ℝ) 1 <;> simp [Z,hx]
  unfold blockGFirst
  simp_rw [he, integral_const_mul, integral_Z, mul_one]

private theorem shellEnergy_first_integrable (v : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/4) :
    IntervalIntegrable (energy v) volume (1/2+a) (1/2+2*a) := by
  exact ((continuousOn_energy v).mono (Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable_of_Icc (by linarith)

/-- The angular L¹ contribution of the delayed variance defect in the first
block, before the Taylor factor Q²/2. Its normalized size is O(v/n). -/
theorem block_first_variance_bound (v : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/4)
    (q : ℝ → ℝ) (hq : ∀ t ∈ Icc (1/2+a) (1/2+2*a), 0 ≤ q t) :
    blockShellBound 1 a (fun t => |blockDelayedSquare 0 0 v t (q t) -
      2*(v:ℝ)*tilt t*blockGFirst 0 t (q t)|) (1572*(v:ℝ)*a^2) := by
  have hei := shellEnergy_first_integrable v ha ha'
  refine ⟨fun t => (energy v t-1)+4*(v:ℝ)*a,
    (hei.sub intervalIntegrable_const).add intervalIntegrable_const,?_,?_⟩
  · intro t ht
    dsimp only
    have ht₀ : 0 ≤ t := by linarith [ht.1]
    have hp : 0 ≤ tilt t := div_nonneg (by linarith [ht.1]) (by linarith)
    have hp' : tilt t ≤ 2*a := (div_le_iff₀ (by linarith : 0 < 1+t)).mpr
      (by nlinarith [ht.2,mul_nonneg ha.le ht₀])
    have hE : 0 ≤ energy v t-1 := by
      rw [← change_from_zero_variance v ht₀]; exact integral_nonneg (fun x => sq_nonneg _)
    rw [blockDelayedSquare_zero v ht₀,blockGFirst_zero,
      show Real.exp (-(q t))*(energy v t-1)-2*(v:ℝ)*tilt t*Real.exp (-(q t)) =
        Real.exp (-(q t))*((energy v t-1)-2*(v:ℝ)*tilt t) by ring,abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ |(energy v t-1)-2*(v:ℝ)*tilt t| :=
        mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hq t ht)))
      _ ≤ _ := (abs_sub _ _).trans (by
        rw [abs_of_nonneg hE,abs_of_nonneg (by positivity : 0 ≤ 2*(v:ℝ)*tilt t)]
        nlinarith only [mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg (α:=ℝ) v)])
  · have hs := (div_le_iff₀ ha).mp (changeShell_energy_bound v ha ha')
    have hi : IntervalIntegrable (fun t => energy v t-1) volume (1/2+a) (1/2+2*a) :=
      hei.sub intervalIntegrable_const
    simp only [Nat.cast_one,one_mul]
    rw [intervalIntegral.integral_add hi intervalIntegrable_const,
      intervalIntegral.integral_sub hei intervalIntegrable_const,
      intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
    linarith

/-- The first full-block contribution to the delayed shell budget, with
the lag at zero. -/
theorem blockLaplace_first_step_shell_bound (v : ℕ) {a Q : ℝ} (ha : 0 < a) (ha' : a ≤ 1/4)
    (q : ℝ → ℝ) (hq : ∀ t ∈ Icc (1/2+a) (1/2+2*a), 0 ≤ q t) :
    blockShellBound 1 a (fun t => Q*|blockLinear 0 v t (q t)| +
      Q^2/2*|blockDelayedSquare 0 0 v t (q t)-2*(v:ℝ)*tilt t*blockGFirst 0 t (q t)| +
      Q^2*blockJumpSquare 0 0 t) (Q^2/2*(1572*(v:ℝ)*a^2)) := by
  obtain ⟨E,hEi,hE,hEb⟩ := block_first_variance_bound v ha ha' q hq
  refine ⟨fun t => (Q^2/2)*E t,hEi.const_mul _,?_,?_⟩
  · intro t ht
    dsimp only
    have ht₀ : 0 ≤ t := by linarith [ht.1]
    have hz : blockJumpSquare 0 0 t = 0 := by simp [blockJumpSquare,blockMultiplicityChange]
    rw [blockLinear_zero v ht₀, abs_zero, mul_zero, zero_add, hz, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (hE t ht) (by positivity)
  · simp only [Nat.cast_one, one_mul] at hEb ⊢
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hEb (by positivity)

end Favard
