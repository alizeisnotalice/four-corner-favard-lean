import Favard.Energy

/-! At slope 1/2 every projected address begins at a distinct multiple
of 4⁻ⁿ. Away from it the starts move affinely in the parameter p. -/
noncomputable section
open MeasureTheory Set
namespace Favard

def tilt (t : ℝ) : ℝ := (t - 1/2) / (1+t)
def tileStart (M i : ℕ) (d t : ℝ) : ℝ := (i : ℝ) / M + d * tilt t
def tile (M i : ℕ) (d t : ℝ) : ℝ → ℝ :=
  (Icc (tileStart M i d t) (tileStart M i d t + 1/(M:ℝ))).indicator (fun _ => 1)

def tilePair (M i j : ℕ) (d e t : ℝ) : ℝ :=
  ∫ x : ℝ, tile M i d t x * tile M j e t (4 * tilt t - x)

def HasTiles (n : ℕ) (d : ℕ → ℝ) : Prop :=
  (∀ i < 4^n, |d i| ≤ 1) ∧
  (∀ i < 4^n, ∀ t : ℝ, 1/2 ≤ t → t ≤ 1 → 0 ≤ tileStart (4^n) i (d i) t) ∧
  (∀ t : ℝ, 1/2 ≤ t → t ≤ 1 → ∀ x : ℝ,
    Z n t x = ∑ i ∈ Finset.range (4^n), tile (4^n) i (d i) t x)

end Favard
