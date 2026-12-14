import Favard.Basic

/-! The basic band is expressed in slope coordinates, so the tiling
direction is 1/2. All tests here integrate with respect to dt. -/
noncomputable section
open Filter Topology Set
namespace Favard

def band (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in (1 / 2 : ℝ)..1, slopeLength n t * f t

def Concentration : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Icc (1 / 2) 1) →
    Tendsto (fun n : ℕ => (n : ℝ) * band n f / Real.log n) atTop (𝓝 (9 / 4 * f (1 / 2)))

def directWeight (l : ℕ) (t : ℝ) : ℝ := weight ((1 / 4 : ℝ)^l * t)

def reflectedWeight (l : ℕ) (t : ℝ) : ℝ := directWeight l (1 / (4*t)) / (8*t^3)

def foldTerm (n l : ℕ) : ℝ :=
  band (n-l) (directWeight l) + band (n-l-1) (reflectedWeight l)

def foldRemainder (n : ℕ) : ℝ :=
  4 / Real.pi * ∫ t in (0:ℝ)..(1/4:ℝ)^n, slopeLength n t * weight t

end Favard
