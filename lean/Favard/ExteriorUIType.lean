import Favard.ExteriorMajorant

noncomputable section
open Set MeasureTheory Filter
namespace Favard
/-- Uniform absolute continuity of the normalized projected lengths on a compact slope interval. -/
def exteriorUniformIntegral (a b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ S : Set ℝ,
    MeasurableSet S → S ⊆ Ioc a b → volume.real S < δ →
    (n:ℝ)/Real.log n * (∫ t in S, slopeLength n t) ≤ ε
end Favard
