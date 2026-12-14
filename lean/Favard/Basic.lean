import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Deterministic finite square approximants. Length is real Lebesgue measure.
The public target uses the actual orthogonal projection, with angles in radians. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace Favard

def cantor : ℕ → Set ℝ
  | 0 => Icc 0 1
  | n + 1 => (fun x : ℝ => x / 4) '' cantor n ∪
      (fun x : ℝ => (x + 3) / 4) '' cantor n

def squares (n : ℕ) : Set (ℝ × ℝ) := cantor n ×ˢ cantor n

def projected (n : ℕ) (a b : ℝ) : Set ℝ :=
  (fun x : ℝ × ℝ => a * x.1 + b * x.2) '' squares n

def projLength (n : ℕ) (a b : ℝ) : ℝ := volume.real (projected n a b)

def slopeLength (n : ℕ) (t : ℝ) : ℝ := projLength n 1 t

def angleLength (n : ℕ) (θ : ℝ) : ℝ := projLength n (Real.cos θ) (Real.sin θ)

def favardLength (n : ℕ) : ℝ :=
  (∫ θ in (0 : ℝ)..Real.pi, angleLength n θ) / Real.pi

def weight (t : ℝ) : ℝ := (1 + t ^ 2) ^ (-(3 : ℝ) / 2)

def coeffTerm (l : ℕ) : ℝ := (1 / 8 : ℝ) ^ l * weight ((1 / 4 : ℝ) ^ l / 2)

def coefficient : ℝ := 18 / Real.pi * ∑' l : ℕ, coeffTerm l

def OrderStatement : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ n : ℕ, 2 ≤ n →
    c * Real.log n / n ≤ favardLength n ∧ favardLength n ≤ C * Real.log n / n

def LimitStatement : Prop :=
  Tendsto (fun n : ℕ => (n : ℝ) * favardLength n / Real.log n) atTop (𝓝 coefficient)

end Favard
