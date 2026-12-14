import Favard.Basic

/-! Exact late contraction when the square estimate is obtained from
the weighted smoothed moment by Hölder. -/
namespace Favard

theorem refined_weak_late_multiplier_mem :
    let τ : ℝ := 4*(847/2500)^2
    let ρ : ℝ := 1191/1000
    0 < (τ^(2/3:ℝ))^(3/11:ℝ)*ρ^(8/11:ℝ) ∧
      (τ^(2/3:ℝ))^(3/11:ℝ)*ρ^(8/11:ℝ) < 1 := by
  let τ : ℝ := 4*(847/2500)^2
  let ρ : ℝ := 1191/1000
  let K := (τ^(2/3:ℝ))^(3/11:ℝ)*ρ^(8/11:ℝ)
  have hτ : 0 < τ := by norm_num [τ]
  have hρ : 0 < ρ := by norm_num [ρ]
  have hK : 0 < K := by dsimp only [K]; positivity
  have hpow : K^11 = τ^2*ρ^8 := by
    unfold K
    rw [mul_pow, ← Real.rpow_mul_natCast (Real.rpow_nonneg hτ.le _),
      ← Real.rpow_mul_natCast hρ.le, ← Real.rpow_mul hτ.le]
    norm_num
  refine ⟨hK,?_⟩
  by_contra! h
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show 1 ≤ K from h) 11
  rw [one_pow,hpow] at hp
  norm_num [τ,ρ] at hp

end Favard
