import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Polynomial loss for blocks no longer than the current prefix. -/

noncomputable section
namespace Favard

theorem laggedDoubling_polynomial {C ρ : ℝ} (hC : 1 ≤ C) (hρ : 0 ≤ ρ) :
    ∃ d : ℕ, ∀ m : ℕ, 1 ≤ m → ∀ (E : ℕ → ℝ), (∀ k, 0 ≤ E k) →
      (∀ k v : ℕ, m ≤ k → v ≤ k → E (k+v) ≤ C*ρ^v*E k) →
      ∀ b : ℕ, E (m+b) ≤ C*((b:ℝ)+1)^d*ρ^b*E m := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 3/2)
  refine ⟨d,?_⟩
  intro m hm E hE hstep b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases hbm : b ≤ m
    · refine (hstep m b le_rfl hbm).trans ?_
      have hb : 1 ≤ ((b:ℝ)+1)^d := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) b])
      have hp := mul_le_mul_of_nonneg_right hb (mul_nonneg (zero_le_one.trans hC)
        (mul_nonneg (pow_nonneg hρ b) (hE m)))
      nlinarith only [hp]
    · let l := b/2
      let v := b-l
      have hb : 2 ≤ b := by omega
      have hl : l < b := by dsimp [l]; omega
      have hlv : l+v = b := by dsimp [v]; omega
      have hv : v ≤ m+l := by dsimp [v,l]; omega
      have hll : 2*l ≤ b := by dsimp [l]; omega
      have hlin : (3/2:ℝ)*((l:ℝ)+1) ≤ (b:ℝ)+1 := by
        have h1 : 2*(l:ℝ) ≤ b := by exact_mod_cast hll
        have h2 : (2:ℝ) ≤ b := by exact_mod_cast hb
        linarith
      have hpow := pow_le_pow_left₀ (show 0 ≤ (3/2:ℝ)*((l:ℝ)+1) by positivity) hlin d
      rw [mul_pow] at hpow
      have hcoef : C*((l:ℝ)+1)^d ≤ ((b:ℝ)+1)^d :=
        (mul_le_mul_of_nonneg_right hd.le (by positivity)).trans hpow
      have he := hstep (m+l) v (by omega) hv
      rw [Nat.add_assoc,hlv] at he
      refine he.trans ?_
      refine (mul_le_mul_of_nonneg_left (ih l hl) (mul_nonneg (zero_le_one.trans hC)
        (pow_nonneg hρ v))).trans ?_
      have hr : ρ^v*ρ^l = ρ^b := by rw [← pow_add,add_comm v l,hlv]
      rw [show C*ρ^v*(C*((l:ℝ)+1)^d*ρ^l*E m) =
        (C*((l:ℝ)+1)^d)*(C*(ρ^v*ρ^l)*E m) by ring,hr]
      have hg := mul_le_mul_of_nonneg_right hcoef
        (mul_nonneg (mul_nonneg (zero_le_one.trans hC) (pow_nonneg hρ b)) (hE m))
      nlinarith only [hg]

end Favard
