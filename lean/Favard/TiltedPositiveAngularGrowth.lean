import Favard.TiltedPositiveAngularMesh

/-! Iteration of the angular block estimate with a polynomial loss. -/

noncomputable section
open MeasureTheory Set Finset
namespace Favard.TiltedPositiveAngular

/-- Halving the number of appended digits absorbs every block constant in a
fixed polynomial. The exponent is uniform over all the allowed bin widths. -/
theorem gridMoment_growth (h : ℤ) {r : ℕ} (hr : 0 < r) {C ρ c₀ : ℝ}
    (hm : SpatialMoment h r C ρ) (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hc₀ : 0 < c₀) :
    ∃ N : ℕ, ∀ (a c : ℝ) (P : List ℤ) (b : ℕ),
      0 < P.length → c₀ ≤ c → c ≤ 1/2 → meshBin a c P.length 0 ⊆ strip →
      gridMoment a c P h b r ≤
        ((b:ℝ)+1)^N * ρ^b * gridMoment a c P h 0 r := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((3:ℝ)^r*C/c₀) (show (1:ℝ) < 3/2 by norm_num)
  refine ⟨N, ?_⟩
  intro a c P b hP hc hc' hstrip
  have hcp : 0 < c := hc₀.trans_le hc
  have hK : (3:ℝ)^r*C/c ≤ (3/2:ℝ)^N :=
    (div_le_div_of_nonneg_left (mul_nonneg (by positivity) hC) hc₀ hc).trans hN.le
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases hb : b = 0
    · subst b
      simp only [Nat.cast_zero, zero_add, one_pow, pow_zero, one_mul, le_refl]
    let n := b/2
    let v := b-n
    have hn : n < b := by dsimp [n]; omega
    have hnv : n+v = b := by dsimp [v]; omega
    have hv : v ≤ P.length+n := by dsimp [v,n]; omega
    have hpoly : (3/2:ℝ)*((n:ℝ)+1) ≤ (b:ℝ)+1 := by
      have hn' : 3*n+1 ≤ 2*b := by dsimp [n]; omega
      have he : (3:ℝ)*(n:ℝ)+1 ≤ 2*(b:ℝ) := by exact_mod_cast hn'
      linarith only [he]
    have hstep := gridMoment_step a c P h n v hv hr hm hcp hc' hstrip
    rw [hnv] at hstep
    calc
      _ ≤ ((3:ℝ)^r*C/c)*ρ^v * gridMoment a c P h n r := hstep
      _ ≤ (3/2:ℝ)^N*ρ^v * (((n:ℝ)+1)^N*ρ^n * gridMoment a c P h 0 r) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hK (pow_nonneg hρ _))
          (ih n hn) (gridMoment_nonneg _ _ _ _ _ _) (by positivity)
      _ = ((3/2:ℝ)*((n:ℝ)+1))^N * ρ^b * gridMoment a c P h 0 r := by
        rw [mul_pow, ← hnv, pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hpoly N) (pow_nonneg hρ _))
        (gridMoment_nonneg _ _ _ _ _ _)

end Favard.TiltedPositiveAngular

#print axioms Favard.TiltedPositiveAngular.gridMoment_growth
