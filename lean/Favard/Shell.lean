import Favard.Band

/-! Discrete shells fill the slope band from the right. The last partial
shell will be controlled by the unit hull. -/
noncomputable section
open Filter Topology
namespace Favard

def radius (k : ℕ) : ℝ := (1/2 : ℝ)^(k+1)

def shell (n k : ℕ) : ℝ :=
  (n : ℝ) * ∫ t in (1/2 + radius (k+1))..(1/2 + radius k), slopeLength n t

def exteriorVanishing : Prop :=
  ∀ c : ℝ, 1/2 < c → c < 1 →
    Tendsto (fun n : ℕ => (n:ℝ) * (∫ t in c..1, slopeLength n t) / Real.log n)
      atTop (𝓝 0)

def shellUpper : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ,
    shell n k ≤ C * (1 + radius k * Real.log n)

def shellInterior : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → δ < 1/2 →
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, δ * (Nat.log 2 n : ℝ) ≤ k →
      (k : ℝ) ≤ (1 - δ) * (Nat.log 2 n : ℝ) →
      |shell n k - 9/4 * Real.log 2| ≤ ε

end Favard
