import Favard.CubicCoefficients
import Favard.CubicInfinite

/-! Coefficient bounds for the actual finite and infinite projection transforms. -/

noncomputable section
open MeasureTheory Set
namespace Favard

theorem continuous_projectionLawFourier_frequency {t : ℝ} (ht : t ≠ -1) :
    Continuous (projectionLawFourier t) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  have hc : Continuous (fun y : ℝ => (t,y)) := continuous_const.prodMk continuous_id
  have h : ContinuousAt projectionLawFourier.uncurry (t,s) :=
    continuousAt_projectionLawFourier (p := (t,s)) ht
  exact h.comp (x := s) hc.continuousAt

/-- Arbitrary coefficients of modulus at least one half preserve the full-line
weighted integrability of a triple at a direction with finite cubic Fourier mass. -/
theorem projectionLawFourier_triple_coeff_le {t : ℝ} (ht : t ≠ -1)
    (h : Integrable (weightedCube (fun s => ‖projectionLawFourier t s‖)))
    {c₁ c₂ c₃ : ℝ} (hc₁ : 1/2 ≤ |c₁|) (hc₂ : 1/2 ≤ |c₂|) (hc₃ : 1/2 ≤ |c₃|) :
    Integrable (fun s => cubicWeight s * ‖projectionLawFourier t (c₁*s) *
      projectionLawFourier t (c₂*s) * projectionLawFourier t (c₃*s)‖) ∧
    (∫ s, cubicWeight s * ‖projectionLawFourier t (c₁*s) *
      projectionLawFourier t (c₂*s) * projectionLawFourier t (c₃*s)‖) ≤
      4*∫ s, weightedCube (fun y => ‖projectionLawFourier t y‖) s := by
  let f (s : ℝ) := ‖projectionLawFourier t s‖
  have hf : Continuous f := (continuous_projectionLawFourier_frequency ht).norm
  have hn (s : ℝ) : 0 ≤ f s ∧ f s ≤ f s := ⟨norm_nonneg _, le_rfl⟩
  have eqf : weightedCubicTriple f f f c₁ c₂ c₃ = (fun s =>
      cubicWeight s * ‖projectionLawFourier t (c₁*s) *
      projectionLawFourier t (c₂*s) * projectionLawFourier t (c₃*s)‖) := by
    funext s
    simp only [weightedCubicTriple, f, norm_mul, mul_assoc]
  have H := weightedCubicTriple_full h hf hf hf hn hn hn hc₁ hc₂ hc₃
  rw [eqf] at H
  exact H


namespace TripleGeometry

/-- The finite projected transform of two ordered binary words with reflected second axis. -/
def finiteProjectionFourier (b : ℕ) (z s : ℝ) : ℂ :=
  (4:ℂ)⁻¹^b * ∑ p : Bits b × Bits b,
    fourierAtom ((1-z)*bitValue p.1.val - z*bitValue p.2.val) s

private theorem norm_finiteProjectionFourier (b : ℕ) (z s : ℝ) :
    ‖finiteProjectionFourier b z s‖ = cubicProjection b z s := norm_pair_bitFourier b z s

/-- The actual finite transforms obey the single-cube bound on the cutoff window. -/
theorem finiteProjectionFourier_triple_coeff_le (b j₁ j₂ j₃ : ℕ)
    (h₁ : b ≤ j₁) (h₂ : b ≤ j₂) (h₃ : b ≤ j₃) (z : ℝ) {c₁ c₂ c₃ R : ℝ}
    (hc₁ : |c₁| ∈ Icc (1/2:ℝ) 2) (hc₂ : |c₂| ∈ Icc (1/2:ℝ) 2)
    (hc₃ : |c₃| ∈ Icc (1/2:ℝ) 2) (hR : 0 ≤ R) (hRU : 2*R ≤ cubicCutoff b) :
    (∫ s in -R..R, cubicWeight s * ‖finiteProjectionFourier j₁ z (c₁*s) *
      finiteProjectionFourier j₂ z (c₂*s) * finiteProjectionFourier j₃ z (c₃*s)‖) ≤
      4 * ∫ s in -(cubicCutoff b)..cubicCutoff b,
        cubicWeight s * ‖finiteProjectionFourier b z s‖^3 := by
  simpa only [norm_mul, norm_finiteProjectionFourier, weightedCube,
    weightedCubicTriple, mul_assoc] using cubicProjection_triple_coeff_le b j₁ j₂ j₃ h₁ h₂ h₃ z
      hc₁ hc₂ hc₃ hR hRU

end TripleGeometry
end Favard
