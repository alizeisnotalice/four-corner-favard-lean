import Favard.Basic
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Polynomial growth under ceiling-halving, used after removing exponential moment growth. -/
namespace Favard

theorem polynomial_of_halving {C : ℝ} (hC : 0 < C) (Y : ℕ → ℝ)
    (h : ∀ n : ℕ, 2 ≤ n → Y n ≤ C*(Y ((n+1)/2)+(n:ℝ)+1)) :
    ∃ K : ℝ, 0 < K ∧ ∃ d : ℕ, ∀ n : ℕ, Y n ≤ K*((n:ℝ)+1)^d := by
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt (2*C) (by norm_num : (1:ℝ) < 4/3)
  let d := e+1
  let K := max (max (max (Y 0) (Y 1)) (2*C)) 1
  have hK₀ : 1 ≤ K := le_max_right _ _
  have hK : 0 < K := zero_lt_one.trans_le hK₀
  have hKC : 2*C ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hd : 2*C ≤ (4/3:ℝ)^d := he.le.trans (pow_le_pow_right₀ (by norm_num) (by omega : e≤d))
  refine ⟨K,hK,d,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · let m := (n+1)/2
      have hi := ih m (by dsimp [m]; omega)
      have hscale : (4/3:ℝ)*((m:ℝ)+1) ≤ (n:ℝ)+1 := by
        have : (4:ℝ)*((m:ℝ)+1) ≤ 3*((n:ℝ)+1) := by
          exact_mod_cast (show 4*(m+1) ≤ 3*(n+1) by dsimp [m]; omega)
        linarith
      have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (4/3:ℝ)*((m:ℝ)+1)) hscale d
      rw [mul_pow] at hs
      have hsmall := (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ ((m:ℝ)+1)^d)).trans hs
      have hlarge : (n:ℝ)+1 ≤ ((n:ℝ)+1)^d := by
        simpa using (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n] : 1 ≤ (n:ℝ)+1)
          (by dsimp [d]; omega : 1 ≤ d))
      have hcost := (mul_le_mul_of_nonneg_right hKC (by positivity : 0 ≤ (n:ℝ)+1)).trans
        (mul_le_mul_of_nonneg_left hlarge hK.le)
      have hrec := h n hn
      change Y n ≤ C*(Y m+(n:ℝ)+1) at hrec
      linarith only [hrec,mul_le_mul_of_nonneg_left hi hC.le,
        mul_le_mul_of_nonneg_left hsmall hK.le,hcost]
    · have hn' : n=0 ∨ n=1 := by omega
      rcases hn' with rfl | rfl
      · simpa using (show Y 0 ≤ K from (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
      · have hy : Y 1 ≤ K := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
        exact hy.trans (le_mul_of_one_le_right hK.le (one_le_pow₀ (by norm_num)))
end Favard
