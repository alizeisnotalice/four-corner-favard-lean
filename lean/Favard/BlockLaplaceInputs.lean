import Favard.BlockLaplaceVariance

/-! Shell moment hypotheses for the signed-change Laplace argument. The
second-moment and jump hypotheses contain no Laplace-transform differences. -/
noncomputable section
open MeasureTheory Set Filter Topology Finset
namespace Favard

/-- A normalized shell bound by an integrable majorant. The scalar b is a bound
on the unnormalized angular integral multiplied by n. -/
def blockShellBound (n : ℕ) (a : ℝ) (f : ℝ → ℝ) (b : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, IntervalIntegrable g volume (1/2+a) (1/2+2*a) ∧
    (∀ t ∈ Icc (1/2+a) (1/2+2*a), f t ≤ g t) ∧
    (n:ℝ)*(∫ t in (1/2+a)..(1/2+2*a), g t) ≤ b

/-- The first-order signed term, the delayed variance defect in (5), and the
delay second moment from (4), with the deterministic parameter majorant Q. -/
def LaplaceBlockMesh.delayedError {n : ℕ} (B : LaplaceBlockMesh n)
    (lag : ℕ → ℕ) (A Q t : ℝ) : ℝ :=
  ∑ i ∈ range B.count,
    let u := B.cut i
    let v := B.cut (i+1)
    let q := blockParameter n v A (tilt t)
    Q*|blockLinear u v t q| +
      Q^2/2*|blockDelayedSquare (lag i) u v t q-2*((v:ℝ)-(u:ℝ))*tilt t*blockGFirst u t q| +
      Q^2*blockJumpSquare u (lag i) t

def LaplaceBlockMesh.energySum {n : ℕ} (B : LaplaceBlockMesh n) (Q t : ℝ) : ℝ :=
  ∑ i ∈ range B.count, Q^2*blockJumpSquare (B.cut (i+1)) (B.cut i) t

def LaplaceBlockMesh.tailSum {n : ℕ} (B : LaplaceBlockMesh n) (Q T t : ℝ) : ℝ :=
  ∑ i ∈ range B.count, Q^2*blockTailSquare (B.cut (i+1)) (B.cut i) T t

private theorem square_nonneg' (v u : ℕ) (t : ℝ) : 0 ≤ blockJumpSquare v u t :=
  integral_nonneg (fun _ => sq_nonneg _)

private theorem tail_nonneg' (v u : ℕ) (t T : ℝ) : 0 ≤ blockTailSquare v u T t :=
  integral_nonneg (fun _ => by split <;> positivity)

private theorem blockTaylor_mesh_moments {n : ℕ} (B : LaplaceBlockMesh n) (lag : ℕ → ℕ)
    {t A Q T : ℝ} (hn : 0 < n) (hp : 0 < tilt t) (hA : 0 < A) (hT : 0 ≤ T)
    (hQ : A/((n:ℝ)*tilt t) ≤ Q) :
    B.taylorError A t ≤ B.delayedError lag A Q t + 4*B.tailSum Q T t +
      (4*Q*T)*B.energySum Q t := by
  unfold LaplaceBlockMesh.taylorError LaplaceBlockMesh.delayedError LaplaceBlockMesh.energySum
    LaplaceBlockMesh.tailSum
  simp only [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  let u := B.cut i
  let v := B.cut (i+1)
  let q := blockParameter n v A (tilt t)
  have hv : v ≤ n := B.end_eq ▸ B.mono (Nat.succ_le_of_lt (mem_range.mp hi))
  have hq : 0 < q := blockParameter_pos hn hv hA hp
  have hqQ : q ≤ Q := (blockParameter_le hn hv hA hp).trans hQ
  have hQ₀ := hq.le.trans hqQ
  let F := |blockLinear u v t q|
  let V := |blockDelayedSquare (lag i) u v t q-2*((v:ℝ)-(u:ℝ))*tilt t*blockGFirst u t q|
  let W := blockJumpSquare v u t
  let D := blockJumpSquare u (lag i) t
  let J := blockTailSquare v u T t
  have hW : 0 ≤ W := square_nonneg' _ _ _
  have hD : 0 ≤ D := square_nonneg' _ _ _
  have hJ : 0 ≤ J := tail_nonneg' _ _ _ _
  apply (blockTaylorError_le_delayed (lag i) u v t hq.le hT).trans
  change q*F+q^2/2*V+q^2*(4*q*T*W+4*J+D) ≤
    (Q*F+Q^2/2*V+Q^2*D)+4*(Q^2*J)+(4*Q*T)*(Q^2*W)
  calc
    _ ≤ Q*F+Q^2/2*V+Q^2*(4*Q*T*W+4*J+D) := by
      have hF : 0 ≤ F := abs_nonneg _
      have hV : 0 ≤ V := abs_nonneg _
      gcongr
    _ = _ := by ring

/-- Analytic hypotheses (4),(5) and the signed linear estimate, uniformly on
the chosen mesh. The delay function returns the earlier depth at each block. -/
def delayedBlockMomentControl (B : (n : ℕ) → ℝ → LaplaceBlockMesh n)
    (lag : ℕ → ℝ → ℕ → ℕ) : Prop :=
  ∀ A : ℝ, 0 < A → ∀ γ : ℝ, 0 < γ → γ < 1/2 →
    ∃ K : ℝ, 0 < K ∧ ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      let a := radius (k+1)
      let Q := 2*A/((n:ℝ)*a)
      (n:ℝ)^(-1+γ) ≤ a → a ≤ (n:ℝ)^(-γ) →
        (B n a).squareSize ≤ η ∧
        blockShellBound n a ((B n a).delayedError (lag n a) A Q) η ∧
        blockShellBound n a ((B n a).energySum Q) K

/-- Lindeberg jump-tail test (3), over the same mesh, including its last block.
Q is fixed over the shell. -/
def blockMeshJumpControl (B : (n : ℕ) → ℝ → LaplaceBlockMesh n) : Prop :=
  ∀ A : ℝ, 0 < A → ∀ γ : ℝ, 0 < γ → γ < 1/2 → ∀ τ : ℝ, 0 < τ →
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, let a := radius (k+1)
      (n:ℝ)^(-1+γ) ≤ a → a ≤ (n:ℝ)^(-γ) →
      blockShellBound n a ((B n a).tailSum (2*A/((n:ℝ)*a)) (τ*((n:ℝ)*a))) η

theorem blockTaylorShellBudget_of_delayed_and_jump {B : (n : ℕ) → ℝ → LaplaceBlockMesh n}
    {lag : ℕ → ℝ → ℕ → ℕ} (h : delayedBlockMomentControl B lag) (hj : blockMeshJumpControl B) :
    blockTaylorShellBudget := by
  intro A hA ε hε γ hγ hγ'
  obtain ⟨K,hK,hK'⟩ := h A hA γ hγ hγ'
  let τ := ε/(16*A*K)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτK : 8*A*τ*K = ε/2 := by dsimp [τ]; field_simp; ring
  filter_upwards [hK' (ε/10) (by positivity),hj A hA γ hγ hγ' τ hτ (ε/10) (by positivity),
    eventually_gt_atTop (0:ℕ)] with n h₁ h₂ hn
  intro k a hlo hup
  let Q := 2*A/((n:ℝ)*a)
  let T := τ*((n:ℝ)*a)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ha : 0 < a := (Real.rpow_pos_of_pos hn' _).trans_le hlo
  have hT : 0 < T := by dsimp [T]; positivity
  obtain ⟨hm,⟨D,hDi,hD,hDb⟩,⟨E,hEi,hE,hEb⟩⟩ := h₁ k hlo hup
  obtain ⟨J,hJi,hJ,hJb⟩ := h₂ k hlo hup
  have hQT : 4*Q*T = 8*A*τ := by dsimp [Q,T]; field_simp; ring
  refine ⟨B n a,hm.trans (by linarith),fun t => D t+4*J t+(8*A*τ)*E t,
    (hDi.add (hJi.const_mul _)).add (hEi.const_mul _),?_,?_⟩
  · intro t ht
    have hau : a ≤ 1/4 := by
      change (1/2:ℝ)^((k+1)+1) ≤ 1/4
      calc
        _ ≤ (1/2:ℝ)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = _ := by norm_num
    have ht₁ : t ≤ 1 := by linarith [ht.2]
    have ht₀ : 0 ≤ t := by linarith [ht.1]
    have hden : 0 < 1+t := by linarith
    have hp : a/2 ≤ tilt t := (le_div_iff₀ hden).mpr (by
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ht₁),ht.1])
    have hp₀ : 0 < tilt t := by linarith
    have hQ : A/((n:ℝ)*tilt t) ≤ Q := by
      apply (div_le_div_iff₀ (mul_pos hn' hp₀) (mul_pos hn' ha)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg hA.le hn'.le)]
    have hle := blockTaylor_mesh_moments (B n a) (lag n a) hn hp₀ hA hT.le hQ
    rw [hQT] at hle
    exact hle.trans (add_le_add (add_le_add (hD t ht) (mul_le_mul_of_nonneg_left (hJ t ht)
      (by norm_num))) (mul_le_mul_of_nonneg_left (hE t ht) (by positivity)))
  · have hii : IntervalIntegrable (fun t => D t+4*J t) volume (1/2+a) (1/2+2*a) :=
      hDi.add (hJi.const_mul 4)
    rw [intervalIntegral.integral_add hii (hEi.const_mul _),
      intervalIntegral.integral_add hDi (hJi.const_mul 4),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    nlinarith only [hDb,hJb,mul_le_mul_of_nonneg_left hEb (show 0 ≤ 8*A*τ by positivity),hτK]

theorem shellLaplaceLaw_of_delayed_and_jump {B : (n : ℕ) → ℝ → LaplaceBlockMesh n}
    {lag : ℕ → ℝ → ℕ → ℕ} (h : delayedBlockMomentControl B lag) (hj : blockMeshJumpControl B) :
    shellLaplaceLaw :=
  shellLaplaceLaw_of_blockTaylorShellBudget (blockTaylorShellBudget_of_delayed_and_jump h hj)

end Favard
