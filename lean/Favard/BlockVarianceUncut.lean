import Favard.BlockVarianceFirst
import Favard.BlockVarianceMoment

/-! Removal of the spatial wall by testing a second time at a small parameter. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal
namespace Favard

/-- Error budget for the uncut variance. The unweighted defect enters with its
sign, so slope averaging requires only signed angular covariance. -/
def blockVarianceUncutBudget (u L d : ℕ) (t q q₀ θ η ρ : ℝ) : ℝ :=
  blockVarianceCutoffBudget u L d t q θ + blockVarianceCutoffBudget u L d t q₀ θ +
  (2*L*tilt t)*(blockVarianceFirstBudget u d t q η ρ + blockVarianceAuxBudget u d t q₀ η) +
  (blockChangeMoment u (u+L) t - 2*L*tilt t)

/-- Genuine finite-block form of the uncut weighted delayed variance estimate.
The small auxiliary parameter may be set to `n⁻⁴` after slope averaging. -/
theorem blockVariance_uncut (u L d : ℕ) (hd : 2*d ≤ u) {t q q₀ θ η ρ : ℝ}
    (hl : 1/2 ≤ t) (hu : t ≤ 1) (hq : 0<q) (hq₀ : 0<q₀) (hθ : 0<θ) (hη : 0<η) (hρ : 0<ρ) :
    |(∫ x, Real.exp (-q*Z (u-2*d) t x)*blockCountChange u (u+L) t x^2) -
      2*L*tilt t*(∫ x,Z u t x * Real.exp (-q*Z u t x))| ≤
      blockVarianceUncutBudget u L d t q q₀ θ η ρ := by
  let X := Z u t
  let X₀ := Z (u-2*d) t
  let U := blockCountChange u (u+L) t
  let χ := blockWallCut (u-2*d) t ((4:ℝ≥0)^(u-d))
  let g := blockDelayedTest u d t q
  let g₀ := blockDelayedTest u d t q₀
  let S := ∫ x, Real.exp (-q*X₀ x)*U x^2
  let V := ∫ x, g x*U x^2
  let V₀ := ∫ x, g₀ x*U x^2
  let M := blockChangeMoment u (u+L) t
  let N := ∫ x, g x*X x
  let N₀ := ∫ x, g₀ x*X x
  let F := ∫ x, Real.exp (-q*X x)*X x
  let P := 2*(L:ℝ)*tilt t
  have hp : 0 ≤ tilt t := div_nonneg (sub_nonneg.mpr hl) (by linarith : 0≤1+t)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hcut := blockVariance_cutoff u L d (by omega) hl hu hq hθ
  change |V-P*N| ≤ _ at hcut
  have hcut₀ := blockVariance_cutoff u L d (by omega) hl hu hq₀ hθ
  change |V₀-P*N₀| ≤ _ at hcut₀
  have hfirst := blockVarianceFirst_bound u d hd t hq.le hη hρ
  change |N-F| ≤ _ at hfirst
  have haux := blockVarianceAux_bound u d hd t hq₀.le hη
  change 1-N₀ ≤ _ at haux
  have hiU := integrable_blockChangeSq u (u+L) t
  have hiS := blockVariance_integrable_expWeight hiU (u-2*d) t hq.le
  have hiV := blockVariance_integrable_cutWeight hiU u d t hq.le
  have hiV₀ := blockVariance_integrable_cutWeight hiU u d t hq₀.le
  have hwall (x : ℝ) : 0 ≤ 1-χ x := sub_nonneg.mpr (blockWallCut_mem _ _ _ _).2
  have hSV : 0 ≤ S-V := by
    change 0 ≤ (∫ x, Real.exp (-q*X₀ x)*U x^2) - ∫ x, g x*U x^2
    rw [← integral_sub hiS hiV]
    apply integral_nonneg
    intro x
    change 0 ≤ Real.exp (-q*X₀ x)*U x^2-g x*U x^2
    have he : Real.exp (-q*X₀ x)*U x^2-g x*U x^2 = (1-χ x)*Real.exp (-q*X₀ x)*U x^2 := by
      dsimp [g,χ,blockDelayedTest,blockWallTest,X₀]; ring
    rw [he]
    exact mul_nonneg (mul_nonneg (hwall x) (Real.exp_pos _).le) (sq_nonneg _)
  have hwall₀ : S-V ≤ M-V₀ := by
    change (∫ x, Real.exp (-q*X₀ x)*U x^2) - (∫ x, g x*U x^2) ≤
      (∫ x, U x^2) - (∫ x, g₀ x*U x^2)
    rw [← integral_sub hiS hiV,← integral_sub hiU hiV₀]
    refine integral_mono (hiS.sub hiV) (hiU.sub hiV₀) fun x => ?_
    change Real.exp (-q*X₀ x)*U x^2-g x*U x^2 ≤ U x^2-g₀ x*U x^2
    have hχ₀ := (blockWallCut_mem (u-2*d) t ((4:ℝ≥0)^(u-d)) x).1
    have he := blockExpWeight_le_one hq.le (Z_nonneg (u-2*d) t x)
    have he₀ := blockExpWeight_le_one hq₀.le (Z_nonneg (u-2*d) t x)
    have hA := mul_le_of_le_one_right (hwall x) he
    have hB := mul_le_of_le_one_right hχ₀ he₀
    have h : (1-χ x)*Real.exp (-q*X₀ x) ≤ 1-χ x*Real.exp (-q₀*X₀ x) := by linarith only [hA,hB]
    have hh := mul_le_mul_of_nonneg_right h (sq_nonneg (U x))
    dsimp only [g,g₀,blockDelayedTest,blockWallTest]
    change Real.exp (-q*X₀ x)*U x^2-χ x*Real.exp (-q*X₀ x)*U x^2 ≤
      U x^2 - χ x*Real.exp (-q₀*X₀ x)*U x^2
    linarith only [hh]
  have hwallB : S-V ≤ M-P + blockVarianceCutoffBudget u L d t q₀ θ +
      P*blockVarianceAuxBudget u d t q₀ η := by
    have h₁ := neg_abs_le (V₀-P*N₀)
    have h₂ := mul_le_mul_of_nonneg_left haux hP
    linarith only [hwall₀,hcut₀,h₁,h₂]
  have hfirstB : |P*(N-F)| ≤ P*blockVarianceFirstBudget u d t q η ρ := by
    rw [abs_mul,abs_of_nonneg hP]
    exact mul_le_mul_of_nonneg_left hfirst hP
  simp_rw [mul_comm (Z u t _)]
  change |S-P*F| ≤ _
  have he : S-P*F = ((S-V)+(V-P*N))+P*(N-F) := by ring
  rw [he]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  rw [abs_of_nonneg hSV]
  dsimp only [blockVarianceUncutBudget]
  change _ ≤ _ + _ + P*(_ + _) + (M-P)
  exact (add_le_add (add_le_add hwallB hcut) hfirstB).trans_eq (by ring)

end Favard
