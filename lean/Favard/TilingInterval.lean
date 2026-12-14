import Favard.ExteriorMajorant

/-! Summation at the tiling direction including the innermost interval below scale 1/n. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

theorem tiling_interval_order : ∃ b : ℝ, 0 < b ∧ b ≤ 1/4 ∧
    exteriorIntervalOrder (1/2) (1/2+b) := by
  obtain ⟨b₀,A,hb₀,hA,h⟩ := near_tiling_shell_bound
  let b := min b₀ (1/4)
  have hb : 0 < b := lt_min hb₀ (by norm_num)
  have hb₁ : b ≤ 1/4 := min_le_right _ _
  have hb₂ : b ≤ b₀ := min_le_left _ _
  let r (k : ℕ) := b*(1/2:ℝ)^k
  have hr₀ (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hr (k : ℕ) : r k ≤ b := by
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) hb.le).trans_eq (mul_one _)
  have hstep (k : ℕ) : 2*r (k+1) = r k := by dsimp [r]; rw [pow_succ]; ring
  refine ⟨b,hb,hb₁,(4*b+A)/Real.log 2+A*b,by positivity,?_⟩
  intro n hn
  let F := fun k => (n:ℝ)*(∫ t in (1/2:ℝ)..(1/2+r k), slopeLength n t)
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1<n))
  have hjump (k : ℕ) : F k ≤ F (k+1)+A*(1+r (k+1)*Real.log n) := by
    have hs := h n hn _ (hr₀ (k+1)) ((hr _).trans hb₁) ((hr _).trans hb₂)
    rw [hstep k] at hs
    have add := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      ((continuous_slopeLength n).intervalIntegrable (1/2) (1/2+r (k+1)))
      ((continuous_slopeLength n).intervalIntegrable (1/2+r (k+1)) (1/2+r k))
    dsimp [F]; rw [← add, mul_add]
    exact add_le_add_right hs _
  have hsum (k : ℕ) : F 0 ≤ F k + A*((k:ℝ)+(b-r k)*Real.log n) := by
    induction k with
    | zero => simp [r]
    | succ k ih =>
      have hsr := hstep k
      rw [Nat.cast_succ]
      linarith only [ih,hjump k,congrArg (fun y : ℝ => A*y*Real.log n) hsr]
  let m := Nat.log 2 n
  have hscale : (n:ℝ) < 2*(2:ℝ)^m := by
    have hx := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    dsimp [m]; rw [pow_succ'] at hx; exact_mod_cast hx
  have hprod : (n:ℝ)*r m ≤ 2*b := by
    have hpow : (2:ℝ)^m*(1/2:ℝ)^m = 1 := by rw [← mul_pow]; norm_num
    dsimp [r]
    linarith only [mul_le_mul_of_nonneg_right hscale.le (hr₀ m).le,
      congrArg (fun u : ℝ => b*u) hpow]
  have htail : F m ≤ 4*b := by
    have hI : (∫ t in (1/2:ℝ)..(1/2+r m), slopeLength n t) ≤ 2*r m := by
      have hu : ∀ t ∈ Icc (1/2:ℝ) (1/2+r m), slopeLength n t ≤ 2 := by
        intro t ht
        exact (slopeLength_le n (by linarith [ht.1])).trans (by linarith [ht.2,hr m])
      have hi := intervalIntegral.integral_mono_on (μ:=volume) (show (1/2:ℝ) ≤ 1/2+r m by linarith [hr₀ m])
        ((continuous_slopeLength n).intervalIntegrable _ _) intervalIntegrable_const hu
      rw [intervalIntegral.integral_const,smul_eq_mul] at hi
      linarith only [hi]
    dsimp [F]
    linarith only [mul_le_mul_of_nonneg_left hI (Nat.cast_nonneg (α:=ℝ) n),hprod]
  have hm : (m:ℝ)*Real.log 2 ≤ Real.log n := by
    have hx : (2:ℝ)^m ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n≠0)
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) hx
  have hL : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hbound := hsum m
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 := mul_le_mul_of_nonneg_left hL (show 0 ≤ (4*b)/Real.log 2 by positivity)
  have h5 := mul_le_mul_of_nonneg_left hm (show 0 ≤ A/Real.log 2 by positivity)
  have hh : A/Real.log 2*Real.log 2=A := div_mul_cancel₀ _ h₂.ne'
  have hh₂ : 4*b/Real.log 2*Real.log 2=4*b := div_mul_cancel₀ _ h₂.ne'
  rw [hh₂] at h4
  have hx : F 0 = (n:ℝ)*(∫ t in (1/2:ℝ)..(1/2+b), slopeLength n t) := by simp [F,r]
  rw [← hx,add_div]
  linarith only [hbound,htail,h4,h5,congrArg (fun x : ℝ => x*m) hh,
    mul_nonneg (mul_nonneg hA.le (hr₀ m).le) hlog.le]

end Favard
