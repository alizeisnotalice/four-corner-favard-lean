import Favard.BlockLaplaceLinear
import Favard.BlockVarianceShell

/-! A common one-block shell budget for the signed linear term, delayed
variance defect, and unweighted delay moment. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

theorem blockParameter_inv_pow_four_le {n j : ℕ} {A p : ℝ} (hn : 0 < n)
    (hj : j ≤ n) (hA : 0 < A) (hp : 0 < p) (hp' : p ≤ 1)
    (hnA : (1+A)/A ≤ (n:ℝ)^3) :
    ((n:ℝ)^4)⁻¹ ≤ blockParameter n j A p := by
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hj₀ : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have hj' : (j:ℝ) ≤ n := by exact_mod_cast hj
  have hpos : 0 < (n:ℝ)+A*((n:ℝ)-(j:ℝ)) := by positivity
  rw [← one_div, blockParameter]
  apply (div_le_div_iff₀ (by positivity) (mul_pos hp hpos)).mpr
  rw [one_mul]
  calc
    _ ≤ (n:ℝ)+A*((n:ℝ)-(j:ℝ)) := mul_le_of_le_one_left hpos.le hp'
    _ ≤ (n:ℝ)*(1+A) := by nlinarith only [mul_nonneg hA.le hj₀]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hA).mp hnA) hn₀.le
      nlinarith only [h]

set_option maxHeartbeats 450000 in
/-- Quantitative shell input for a single block starting after the delay.
The angular bound preserves the signed unweighted variance defect within
the integral of the variance majorant. -/
theorem blockLaplace_delayed_step_shell_bound (n u L d : ℕ) (hn : 0 < n) (hd : 2*d ≤ u)
    {a Q θ η ρ κ D W : ℝ} (ha : 0 < a) (ha' : a ≤ 1/4)
    (hQ : 0 ≤ Q) (hθ : 0 < θ) (hη : 0 < η) (hρ : 0 < ρ) (hκ : 0 < κ)
    (q : ℝ → ℝ) (hq : ∀ t ∈ Icc (1/2+a) (1/2+2*a), ((n:ℝ)^4)⁻¹ ≤ q t ∧ q t ≤ Q)
    (hD : (∫ t in (1/2+a)..(1/2+2*a), blockJumpSquare u (u-2*d) t) ≤ D)
    (hW : (∫ t in (1/2+a)..(1/2+2*a), blockJumpSquare (u+L) u t) ≤ W) :
    let qmin := ((n:ℝ)^4)⁻¹
    let G := fun t => blockVarianceUniformBudget u L d t qmin Q qmin (4*L*a) θ η ρ
    blockShellBound 1 a (fun t => Q*|blockLinear u (u+L) t (q t)| +
      Q^2/2*|blockDelayedSquare (u-2*d) u (u+L) t (q t)-2*L*tilt t*blockGFirst u t (q t)| +
      Q^2*blockJumpSquare u (u-2*d) t)
      (Q^2*θ/2*D + (Q^2*θ⁻¹/2+Q*κ⁻¹/2)*W + (Q+2*Q*κ)*((4:ℝ)^d)⁻¹*a +
        Q^2/2*(∫ t in (1/2+a)..(1/2+2*a), G t) + Q^2*D) := by
  intro qmin G
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hqmin : 0 ≤ qmin := by dsimp [qmin]; positivity
  have hq₀ t (ht : t ∈ Icc (1/2+a) (1/2+2*a)) : 0 ≤ q t ∧ q t ≤ Q :=
    ⟨hqmin.trans (hq t ht).1,(hq t ht).2⟩
  have hi (j k : ℕ) : IntervalIntegrable (blockJumpSquare k j) volume (1/2+a) (1/2+2*a) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
      ((blockChangeMoment_integrable j k).mono_set (Ioc_subset_Ioc (by linarith) (by linarith)))
  obtain ⟨hGi,hG⟩ := blockVariance_shell n u L d hn hd ha ha' hθ hη hρ hq
  obtain ⟨B,hBi,hB,hBb⟩ := blockLinear_shell_bound u L d hd ha hQ hθ hκ q hq₀
    (hi (u-2*d) u) (hi u (u+L)) hD hW
  have hG' (t) (ht : t ∈ Icc (1/2+a) (1/2+2*a)) :
      |blockDelayedSquare (u-2*d) u (u+L) t (q t)-2*L*tilt t*blockGFirst u t (q t)| ≤ G t :=
    hG t ht
  have hGi' : IntervalIntegrable (fun t => (Q^2/2)*G t) volume (1/2+a) (1/2+2*a) := hGi.const_mul _
  have hDi' := (hi (u-2*d) u).const_mul (Q^2)
  refine ⟨fun t => B t+ (Q^2/2)*G t+Q^2*blockJumpSquare u (u-2*d) t,
    (hBi.add hGi').add hDi', ?_, ?_⟩
  · intro t ht
    exact add_le_add (add_le_add (hB t ht)
      (mul_le_mul_of_nonneg_left (hG' t ht) (by positivity))) le_rfl
  · simp only [Nat.cast_one, one_mul] at hBb ⊢
    rw [intervalIntegral.integral_add (hBi.add hGi') hDi', intervalIntegral.integral_add hBi hGi',
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    exact add_le_add (add_le_add hBb le_rfl) (mul_le_mul_of_nonneg_left hD (sq_nonneg Q))

/-- Summing per-block shell majorants gives the input to the Taylor budget.
The outer factor n is applied once, after summing unnormalized angular budgets. -/
theorem LaplaceBlockMesh.delayedError_shell_bound {n : ℕ} (B : LaplaceBlockMesh n)
    (lag : ℕ → ℕ) (A Q a : ℝ) (e : ℕ → ℝ)
    (h : ∀ i ∈ range B.count,
      let u := B.cut i
      let v := B.cut (i+1)
      let q := fun t => blockParameter n v A (tilt t)
      blockShellBound 1 a (fun t => Q*|blockLinear u v t (q t)| +
        Q^2/2*|blockDelayedSquare (lag i) u v t (q t)-
          2*((v:ℝ)-(u:ℝ))*tilt t*blockGFirst u t (q t)| +
        Q^2*blockJumpSquare u (lag i) t) (e i)) :
    blockShellBound n a (B.delayedError lag A Q) ((n:ℝ)*∑ i ∈ range B.count, e i) := by
  classical
  dsimp only [blockShellBound] at h
  choose g hg hdom hsum using h
  let F t := ∑ i ∈ range B.count, if hi : i ∈ range B.count then g i hi t else 0
  have hi (i : ℕ) (hi' : i ∈ range B.count) : IntervalIntegrable
      (fun t => if hi : i ∈ range B.count then g i hi t else 0) volume (1/2+a) (1/2+2*a) := by
    simpa only [dite_eq_left hi'] using hg i hi'
  refine ⟨F,?_,?_,?_⟩
  · have hF : F = ∑ i ∈ range B.count, fun t => if hi : i ∈ range B.count then g i hi t else 0 := by
      funext t
      simp only [F,Finset.sum_apply]
    rw [hF]
    exact IntervalIntegrable.sum (range B.count) hi
  · intro t ht
    unfold LaplaceBlockMesh.delayedError F
    exact sum_le_sum fun i hi' => by simpa only [dite_eq_left hi'] using hdom i hi' t ht
  · unfold F
    rw [intervalIntegral.integral_finsetSum hi]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact sum_le_sum fun i hi' => by simpa only [dite_eq_left hi',Nat.cast_one,one_mul] using hsum i hi'

/-- Unweighted variances bounded by block length give a bounded total
energy on the characteristic mesh. -/
theorem LaplaceBlockMesh.energySum_shell_bound {n : ℕ} (B : LaplaceBlockMesh n)
    (hn : 0 < n) {A a C : ℝ} (ha : 0 < a) (ha' : a ≤ 1/4)
    (h : ∀ i ∈ range B.count,
      (∫ t in (1/2+a)..(1/2+2*a), blockJumpSquare (B.cut (i+1)) (B.cut i) t) ≤
        C*((B.cut (i+1):ℝ)-(B.cut i:ℝ))*a^2) :
    blockShellBound n a (B.energySum (2*A/((n:ℝ)*a))) (4*A^2*C) := by
  let Q := 2*A/((n:ℝ)*a)
  let F i := blockJumpSquare (B.cut (i+1)) (B.cut i)
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hi (i : ℕ) : IntervalIntegrable (F i) volume (1/2+a) (1/2+2*a) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
      ((blockChangeMoment_integrable (B.cut i) (B.cut (i+1))).mono_set
        (Ioc_subset_Ioc (by linarith) (by linarith)))
  have hi' (i : ℕ) : IntervalIntegrable (fun t => Q^2*F i t) volume (1/2+a) (1/2+2*a) :=
    (hi i).const_mul _
  have hS : IntervalIntegrable (B.energySum Q) volume (1/2+a) (1/2+2*a) := by
    have hF : B.energySum Q = ∑ i ∈ range B.count, fun t => Q^2*F i t := by
      funext t
      simp only [LaplaceBlockMesh.energySum,F,Finset.sum_apply]
    rw [hF]
    exact IntervalIntegrable.sum (range B.count) (fun i _ => hi' i)
  refine ⟨B.energySum Q,hS,fun _ _ => le_rfl,?_⟩
  change (n:ℝ)*(∫ t in (1/2+a)..(1/2+2*a), ∑ i ∈ range B.count, Q^2*F i t) ≤ _
  rw [intervalIntegral.integral_finsetSum (fun i _ => hi' i)]
  calc
    _ ≤ (n:ℝ)*∑ i ∈ range B.count, Q^2*(C*((B.cut (i+1):ℝ)-(B.cut i:ℝ))*a^2) := by
      apply mul_le_mul_of_nonneg_left _ hn₀.le
      apply sum_le_sum
      intro i hi₂
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h i hi₂) (sq_nonneg Q)
    _ = (n:ℝ)*(Q^2*C*a^2)*∑ i ∈ range B.count, ((B.cut (i+1):ℝ)-(B.cut i:ℝ)) := by
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by
      let c (i : ℕ) : ℝ := B.cut i
      change (n:ℝ)*(Q^2*C*a^2)*∑ i ∈ range B.count, (c (i+1)-c i) = _
      rw [sum_range_sub c]
      dsimp only [c]
      simp only [B.start_eq,B.end_eq,Nat.cast_zero,sub_zero]
      dsimp [Q]
      field_simp <;> ring

end Favard
