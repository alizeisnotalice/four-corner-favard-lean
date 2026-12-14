import LeanTheoremAudit
import Favard.Lower

open MeasureTheory Set

namespace Paper

noncomputable def projectionAverage (n : ℕ) : ℝ :=
  (∫ θ in (0:ℝ)..Real.pi,
    volume.real ((fun z : ℝ × ℝ => Real.cos θ * z.1 + Real.sin θ * z.2) ''
      (Favard.cantor n ×ˢ Favard.cantor n))) / Real.pi

def lower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → c * Real.log n / n ≤ projectionAverage n

def averagedEnergy : Prop :=
  ∀ (n : ℕ) (a : ℝ), 0 < a → a ≤ 1/2 →
    (∫ t in (1/2+a/2)..(1/2+a), (∫ x : ℝ, Favard.Z n t x ^ 2)) ≤
      a / 2 + 392 * n * a^2

def angular : Prop :=
  ∀ n : ℕ, projectionAverage n = 4 / Real.pi *
    ∫ t in (0:ℝ)..1, Favard.slopeLength n t * (1+t^2)^(-(3:ℝ)/2)

end Paper

#audit_theorem Favard.angular_formula against Paper.angular
#audit_theorem Favard.shell_energy_bound against Paper.averagedEnergy
#audit_theorem Favard.lower_bound against Paper.lower
#print axioms Favard.lower_bound
