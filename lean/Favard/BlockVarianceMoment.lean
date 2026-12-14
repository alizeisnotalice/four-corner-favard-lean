import Favard.BlockVarianceYoung

/-! Pointwise weighted variance with the actual signed block difference and spatial cutoff. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal
namespace Favard
set_option maxHeartbeats 250000

/-- Pointwise error from localization, density coupling, and the signed mixed term. -/
def blockVarianceCutoffBudget (u L d : ℕ) (t q θ : ℝ) : ℝ :=
  blockLocalError u L d t + 2*L*|limitingRate t-tilt t| +
  (2*L*tilt t+2*q⁻¹)*((4:ℝ)^d)⁻¹ +
  (θ*blockChangeMoment (u-2*d) u t+θ⁻¹*blockChangeMoment u (u+L) t)

private theorem blockVariance_cutoff_algebra {V Q J R M N D p ℓ δ a β γ : ℝ}
    (hℓ : 0 ≤ ℓ) (hp : 0 ≤ p) (hEq : V = Q-2*J-2*R) (hM : |M| ≤ 1)
    (hQ : |Q-2*ℓ*D*M| ≤ a) (hMN : |M-N| ≤ δ) (hJ : |J| ≤ β*δ)
    (hR : |R| ≤ γ/2) :
    |V-2*ℓ*p*N| ≤ a+2*ℓ*|D-p|+(2*ℓ*p+2*β)*δ+γ := by
  have h2l : 0 ≤ 2*ℓ := mul_nonneg zero_le_two hℓ
  have h2lp : 0 ≤ 2*ℓ*p := mul_nonneg h2l hp
  have h₁ : |2*ℓ*(D-p)*M| ≤ 2*ℓ*|D-p| := by
    rw [abs_mul,abs_mul,abs_of_nonneg h2l]
    exact mul_le_of_le_one_right (mul_nonneg h2l (abs_nonneg _)) hM
  have h₂ : |2*ℓ*p*(M-N)| ≤ 2*ℓ*p*δ := by
    rw [abs_mul,abs_of_nonneg h2lp]
    exact mul_le_mul_of_nonneg_left hMN h2lp
  have hid : V-2*ℓ*p*N = ((Q-2*ℓ*D*M) + 2*ℓ*(D-p)*M + 2*ℓ*p*(M-N)) - 2*J - 2*R := by
    rw [hEq]; ring
  rw [hid]
  calc
    _ ≤ |(((Q-2*ℓ*D*M) + 2*ℓ*(D-p)*M + 2*ℓ*p*(M-N)) - 2*J)|+|2*R| := abs_sub _ _
    _ ≤ (|((Q-2*ℓ*D*M) + 2*ℓ*(D-p)*M + 2*ℓ*p*(M-N))| + |2*J|)+|2*R| := by
      exact add_le_add (abs_sub _ _) le_rfl
    _ ≤ |(Q-2*ℓ*D*M) + 2*ℓ*(D-p)*M| + |2*ℓ*p*(M-N)| + |2*J| + |2*R| := by
      exact add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ ≤ |Q-2*ℓ*D*M| + |2*ℓ*(D-p)*M| + |2*ℓ*p*(M-N)| + |2*J| + |2*R| := by
      exact add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl
    _ ≤ _ := by
      rw [abs_mul (2:ℝ) J,abs_mul (2:ℝ) R, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
      linarith only [hQ,h₁,h₂,hJ,hR]

/-- Weighted variance with the wall cutoff retained on both sides. Young's
parameter is free and may be chosen after averaging over the slope shell. -/
theorem blockVariance_cutoff (u L d : ℕ) (hd : d ≤ u) {t q θ : ℝ}
    (hl : 1/2 ≤ t) (hu : t ≤ 1) (hq : 0<q) (hθ : 0<θ) :
    let g := blockDelayedTest u d t q
    |(∫ x, g x*blockCountChange u (u+L) t x^2) -
      2*L*tilt t*(∫ x,g x*Z u t x)| ≤
      blockVarianceCutoffBudget u L d t q θ := by
  intro g
  let Y := Z (u+L) t
  let X := Z u t
  let X₀ := Z (u-2*d) t
  let U := blockCountChange u (u+L) t
  let T := blockCountChange (u-2*d) u t
  let V := ∫ x, g x*U x^2
  let Q := delayEnergy (u+L) t g - delayEnergy u t g
  let M := ∫ x, g x ∂projectionLaw t
  let N := ∫ x,g x*X x
  let D := limitingRate t
  let p := tilt t
  let δ := ((4:ℝ)^d)⁻¹
  let J := ∫ x, (g x*X₀ x)*U x
  let R := ∫ x, g x*(T x*U x)
  have ht : 0 ≤ t := by linarith
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hl) (by linarith : 0≤1+t)
  obtain ⟨hcap,hLip⟩ := blockDelayedTest_bounds u d (t := t) hq.le
  have hb (x) : |g x| ≤ 1 := by rw [abs_of_nonneg (hcap x).1]; exact (hcap x).2
  have hmul {f : ℝ → ℝ} (h : Integrable f) : Integrable (fun x => g x*f x) :=
    h.bdd_mul hLip.continuous.measurable.aestronglyMeasurable (Eventually.of_forall hb)
  have hX₀U : Integrable (fun x => X₀ x*U x) :=
    (integrable_Z _ _).mul_bdd (integrable_blockCountChange _ _ _).aestronglyMeasurable
      (Eventually.of_forall (blockCountChange_abs _ _ t))
  have hTU : Integrable (fun x => T x*U x) :=
    (integrable_blockCountChange _ _ _).mul_bdd (integrable_blockCountChange _ _ _).aestronglyMeasurable
      (Eventually.of_forall (blockCountChange_abs _ _ t))
  have hEq : V = Q-2*J-2*R := by
    dsimp only [V,Q,J,R,delayEnergy]
    simp_rw [mul_assoc (g _) (X₀ _) (U _)]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hmul (integrable_Z_sq (u+L) t)) (hmul (integrable_Z_sq u t)),
      ← integral_sub ((hmul (integrable_Z_sq (u+L) t)).sub' (hmul (integrable_Z_sq u t))) ((hmul hX₀U).const_mul 2)]
    rw [← integral_sub _ ((hmul hTU).const_mul 2)]
    · apply integral_congr_ae
      exact Eventually.of_forall fun x => by dsimp [U,T,blockCountChange,X₀]; ring
    · exact (((hmul (integrable_Z_sq (u+L) t)).sub' (hmul (integrable_Z_sq u t))).sub' ((hmul hX₀U).const_mul 2))
  have hM : |M| ≤ 1 := by
    simpa [M,Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := projectionLaw t) (f := g) (C := 1)
      (Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hb x))
  have hQ := blockLocalized_telescope u L d hd hl hu hLip hb
  change |Q-2*L*D*M| ≤ _ at hQ
  have hMN := blockDelayedTest_projection u d hd ht hq.le
  change |M-N| ≤ δ at hMN
  have hJ := blockDelayedTest_density u L d hd ht hq
  change |J| ≤ q⁻¹*δ at hJ
  have hR : |R| ≤ (θ*blockChangeMoment (u-2*d) u t+θ⁻¹*blockChangeMoment u (u+L) t)/2 := by
    refine abs_integral_le_integral_abs.trans ((integral_mono (hmul hTU).abs hTU.abs
      (fun x => ?_)).trans (blockIntegral_young (integrable_blockChangeSq _ _ _) (integrable_blockChangeSq _ _ _) hθ))
    change |g x*(T x*U x)| ≤ |T x*U x|
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hb x)
  have hL : 0 ≤ (L:ℝ) := Nat.cast_nonneg L
  exact blockVariance_cutoff_algebra hL hp hEq hM hQ hMN hJ hR

end Favard
