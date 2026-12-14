import LeanTheoremAudit
import Favard

open Favard MeasureTheory Set Filter Topology
namespace Paper
def strictRate : Prop :=
  ∀ (k : ℕ) {t : ℝ}, 1/2 < t → t ≤ 1 → 0 < (energy (k+1) t - energy k t) / 2

def recoveryError : Prop :=
  ∀ (n : ℕ) {a : ℝ}, 0 < a → a ≤ 1/4 →
    |(n:ℝ)*(∫ t in (1/2+a)..(1/2+2*a), slopeLength n t) - 9/4*Real.log 2| ≤
      4*((∫ t in (1/2+a)..(1/2+2*a),
        |(n:ℝ)*((t-1/2)/(1+t))*(slopeLength n t/(1+t))-1|) / a) + 4*a

def reciprocalIntegral : Prop :=
  ∀ {a b : ℝ}, 1/2 < a → a ≤ b → b ≤ 1 → ∀ {D : ℝ → ℝ},
    AEMeasurable D (volume.restrict (Ioc a b)) →
    (∀ᵐ t ∂volume.restrict (Ioc a b),
      Tendsto (fun k => energyIncrement k t) atTop (𝓝 (D t))) →
    (Summable fun k : ℕ => ∫ t in a..b, energy (k+1) t *
      max (1 / energyIncrement (k+1) t - 1 / energyIncrement k t) 0) →
    (∀ᵐ t ∂volume.restrict (Ioc a b), 0 < D t) ∧ ∀ s : ℕ,
      IntervalIntegrable (fun t => energy s t / D t) volume a b ∧
      (∫ t in a..b, energy s t / D t) ≤ 2*s*(b-a) +
        (∫ t in a..b, 1 / ((t-1/2)/(1+t))) + ∑' k, ∫ t in a..b, recipCost t k
end Paper

#audit_theorem Favard.energyIncrement_pos against Paper.strictRate
#audit_theorem Favard.shell_recovery_bound against Paper.recoveryError
#audit_theorem Favard.integral_energy_ratio_limit against Paper.reciprocalIntegral
