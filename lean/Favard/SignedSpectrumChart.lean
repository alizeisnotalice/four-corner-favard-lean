import Favard.SignedSpectrumLaw
import Favard.SignedMollifierFrozen

/-! The frozen signed test in the actual three-word chart. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

namespace TripleGeometry

/-- The frozen signed chart integral, in the residual coordinates of (5),
as a sum over the actual conditional finite digit law. -/
def signedChartFrozen (b k : ℕ) (g q : ℝ) (x y : Axis) (e₁ e₂ e₃ : Bool) (p : ℝ) :=
  ∫ v₁ in Icc (0:ℝ) 1, ∫ v₃ in Icc (0:ℝ) 1,
    signedResidualPulse e₁ p v₁ * signedResidualPulse e₃ p v₃ *
      ((4:ℝ)^b * ∑ t : SignedTailSample b b (k+b), signedTailWeight b b (k+b) *
        signedResidualPulse e₂ p (middle g q x y (v₁,v₃) -
          (4:ℝ)^b * firstVariation g x y (signedTailX t) (signedTailY t)))

/-- Equation (8) for the exact chart law from (5). -/
theorem signedChartFrozen_bound : ∃ K > 0,
    ∀ (b k : ℕ) {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1/4) (q : ℝ) {x y : Axis},
    x.Admissible g → y.Admissible g →
    ∀ (e₁ e₂ e₃ : Bool), (e₁ = false ∨ e₃ = false) → ∀ {p : ℝ}, p ∈ Set.Icc (0:ℝ) (1/4) →
    |signedChartFrozen b k g q x y e₁ e₂ e₃ p| ≤ K*signedMollifierRadius ((4:ℝ)^b)*
      (1+signedLowMass ((4:ℝ)^b)
        (frozenTailCharacteristic b b (k+b) 1 (-(1-g*r g x y)) (-r g x y) (zZero g x y))) := by
  obtain ⟨K,hK,h⟩ := signedMollifier_frozen_integral
  refine ⟨K,hK,?_⟩
  intro b k g hg hg' q x y hx hy e₁ e₂ e₃ hs p hp
  let w (_ : SignedTailSample b b (k+b)) := signedTailWeight b b (k+b)
  let Y (t : SignedTailSample b b (k+b)) := firstVariation g x y (signedTailX t) (signedTailY t)
  have hα := (parameter_bounds hg hg' hx hy).2.2.2
  have h₁ : |1-g*r g x y| ≤ 1 := abs_le.mpr ⟨by linarith [hα.2],by linarith [hα.1]⟩
  have h₂ : |g*r g x y| ≤ 1 := abs_le.mpr ⟨by linarith [hα.1],by linarith [hα.2]⟩
  have ht : (1:ℝ) ≤ 4^b := one_le_pow₀ (by norm_num)
  have hn (t : SignedTailSample b b (k+b)) : 0 ≤ w t := by dsimp [w,signedTailWeight]; positivity
  have h' := h w Y hn (signedTailWeight_sum b b (k+b)) e₁ e₂ e₃ hs hp.1 hp.2 ht h₁ h₂ (-H g x y/q)
  have hlaw : signedFiniteCharacteristic w Y =
      frozenTailCharacteristic b b (k+b) 1 (-(1-g*r g x y)) (-r g x y) (zZero g x y) := by
    funext s
    simp only [signedFiniteCharacteristic, frozenTailCharacteristic, frozenTailScalar_chart, w, Y]
  rw [hlaw] at h'
  simpa only [signedChartFrozen, middle, sub_eq_add_neg, neg_div, w, Y] using h'

end TripleGeometry
end Favard
