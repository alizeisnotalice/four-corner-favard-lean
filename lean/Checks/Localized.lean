import LeanTheoremAudit
import Favard
open Favard MeasureTheory Set Filter Topology
open scoped NNReal
namespace Paper
def localEnergy : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ i r : ℕ, 16 ≤ r → r ≤ i → ∃ e : ℝ → ℝ,
    IntegrableOn e (Ioc (1/2:ℝ) 1) ∧
    (∫ t in Ioc (1/2:ℝ) 1, e t) ≤ C*((i:ℝ)+1)*(4:ℝ)^(-(r:ℝ)/160) ∧
    ∀ᵐ t ∂volume.restrict (Ioc (1/2:ℝ) 1), 0 ≤ e t ∧
      ∀ g : ℝ → ℝ, (∀ x, |g x| ≤ 1) → LipschitzWith ((4:ℝ≥0)^(i-r)) g →
      |delayEnergy (i+1) t g - delayEnergy i t g -
        2*limitingRate t*(∫ x, g x ∂projectionLaw t)| ≤ e t

def nearLength : Prop :=
  ∃ b A : ℝ, 0 < b ∧ 0 < A ∧ ∀ n : ℕ, 2 ≤ n → ∀ a : ℝ,
    0 < a → a ≤ 1/4 → a ≤ b →
    (n:ℝ)*(∫ t in (1/2+a)..(1/2+2*a), projLength n 1 t) ≤ A*(1+a*Real.log n)

def supportStep : Prop :=
  ∀ {r : ℕ} {t v ε : ℝ} (k : ℕ), 0 ≤ t → 0 < v → v ≤ 1 → 0 ≤ ε → SupportTailFlat r t ε →
    hit t (r+k) ≤ min (hit t r) (survivalTransform k t v +
      hit t r * (survivalTransform k t v / v) + 2*ε)
end Paper

#audit_theorem Favard.localized_energy_law against Paper.localEnergy
#audit_theorem Favard.near_tiling_shell_bound against Paper.nearLength
#audit_theorem Favard.hit_le_survivalTransform_of_flat against Paper.supportStep
