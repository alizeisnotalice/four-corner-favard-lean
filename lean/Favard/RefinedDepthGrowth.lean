import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Iterating the conditional inverse estimate over clipped doublings of depth.
The exponential factor telescopes in the difference of depths, while the
number of factors of the uniform bin constant is logarithmic. -/
namespace Favard

private theorem refined_depth_dyadic (F : ℕ → ℕ → ℝ) {C ρ : ℝ} (hC : 1 ≤ C) (hρ : 0 ≤ ρ)
    (hdiag : ∀ i, 0 ≤ F i i)
    (hzero : ∀ i n, i ≤ n → n ≤ 1 → F i n ≤ C*ρ^(n-i)*F i i)
    (hstep : ∀ i m n, i ≤ m → 0 < m → m ≤ n → n ≤ 2*m → F i n ≤ C*ρ^(n-m)*F i m) :
    ∀ l i n : ℕ, i ≤ n → n ≤ 2^l → F i n ≤ C^(l+1)*ρ^(n-i)*F i i := by
  intro l
  induction l with
  | zero =>
    intro i n hi hn
    simpa only [pow_zero,pow_one,Nat.zero_add] using hzero i n hi (by simpa only [pow_zero] using hn)
  | succ l ih =>
    intro i n hi hn
    let m := 2^l
    have hm : 0 < m := by dsimp [m]; positivity
    have hn2 : n ≤ 2*m := by simpa [m,pow_succ,mul_comm] using hn
    have hmono : C^(l+1) ≤ C^(l+1+1) := pow_le_pow_right₀ hC (by omega)
    have hgeom : 0 ≤ ρ^(n-i)*F i i := mul_nonneg (pow_nonneg hρ _) (hdiag i)
    by_cases hs : n ≤ m
    · exact (ih i n hi hs).trans (by
        rw [mul_assoc,mul_assoc]
        exact mul_le_mul_of_nonneg_right hmono hgeom)
    have hmn : m ≤ n := le_of_lt (lt_of_not_ge hs)
    by_cases him : i ≤ m
    · have hsplit : (n-m)+(m-i)=n-i := by omega
      calc
        _ ≤ C*ρ^(n-m)*F i m := hstep i m n him hm hmn hn2
        _ ≤ C*ρ^(n-m)*(C^(l+1)*ρ^(m-i)*F i i) :=
          mul_le_mul_of_nonneg_left (ih i m him le_rfl) (by positivity)
        _ = _ := by
          rw [show ρ^(n-i) = ρ^(n-m)*ρ^(m-i) by rw [← pow_add,hsplit],show l.succ+1=l+1+1 by omega,pow_succ C (l+1)]
          ring
    · have hi' : 0 < i := by omega
      have hn' : n ≤ 2*i := by omega
      have hCpow : C ≤ C^(l+1+1) := by
        simpa only [pow_one] using (pow_le_pow_right₀ hC (show 1 ≤ l+1+1 by omega))
      exact (hstep i i n le_rfl hi' hi hn').trans (by
        rw [mul_assoc,mul_assoc]
        exact mul_le_mul_of_nonneg_right hCpow hgeom)

/-- A short inverse estimate with one factor C per step gives the same
geometric base ρ over long depth intervals, at polynomial cost. -/
theorem refined_depth_growth (F : ℕ → ℕ → ℝ) {C ρ : ℝ} (hC : 1 ≤ C) (hρ : 0 ≤ ρ)
    (hdiag : ∀ i, 0 ≤ F i i)
    (hzero : ∀ i n, i ≤ n → n ≤ 1 → F i n ≤ C*ρ^(n-i)*F i i)
    (hstep : ∀ i m n, i ≤ m → 0 < m → m ≤ n → n ≤ 2*m → F i n ≤ C*ρ^(n-m)*F i m) :
    ∃ D : ℕ, ∀ i n, i ≤ n → F i n ≤ C^2*((n:ℝ)+1)^D*ρ^(n-i)*F i i := by
  obtain ⟨D,hD⟩ := pow_unbounded_of_one_lt C (show (1:ℝ)<2 by norm_num)
  refine ⟨D,fun i n hi => ?_⟩
  let l := Nat.log 2 (n+1)
  have hn : n ≤ 2^(l+1) := (Nat.lt_pow_succ_log_self (by decide : 1<2) (n+1)).le.trans' (by omega)
  have hp : (2:ℝ)^l ≤ (n:ℝ)+1 := by
    exact_mod_cast (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n))
  have hCl : C^l ≤ ((n:ℝ)+1)^D := calc
    _ ≤ ((2:ℝ)^D)^l := pow_le_pow_left₀ (zero_le_one.trans hC) hD.le _
    _ = ((2:ℝ)^l)^D := by rw [← pow_mul,← pow_mul,mul_comm]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hp _
  have hpoly : C^(l+1+1) ≤ C^2*((n:ℝ)+1)^D := by
    rw [show l+1+1=l+2 by omega,pow_add,mul_comm (C^l)]
    exact mul_le_mul_of_nonneg_left hCl (by positivity)
  exact (refined_depth_dyadic F hC hρ hdiag hzero hstep (l+1) i n hi hn).trans (by
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_right hpoly (mul_nonneg (pow_nonneg hρ _) (hdiag i)))

end Favard
#print axioms Favard.refined_depth_growth
