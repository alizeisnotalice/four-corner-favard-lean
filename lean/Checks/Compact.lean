import LeanTheoremAudit
import Favard
open Favard MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Paper

def squaredRelativeChange : Prop :=
  ∀ {a b : ℝ}, 1/2 < a → a < b → b ≤ 1 → ∃ C : ℝ, 0 < C ∧ ∀ m k : ℕ, k ≤ m →
    (∫ t in Icc a b, |(energyIncrement (m+k+1) t-energyIncrement (m+k) t)/energyIncrement m t|^2)
      ≤ C*(9/16:ℝ)^k

def concreteExterior : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 2 ≤ n →
    (n:ℝ)*(∫ t in (1727/2593:ℝ)..(1729/2591), projLength n 1 t) ≤ B*Real.log n

def supportDiscrepancy : Prop :=
  ∀ {t : ℝ}, 1/2 < t → tilt t ≤ 1/64 → ∀ n : ℕ, ∀ {u v : ℝ},
    0 ≤ u → u ≤ v → v ≤ 1 →
    |volume.real (depthSupport n t ∩ Icc u v)-hit t n*(v-u)| ≤
      80*tilt t*Real.log (1/tilt t)*hit t n

def finiteCubicSpectrum : Prop :=
  ∀ b : ℕ, (∫ z in (1/4:ℝ)..3/4, ∫ s in -cubicCutoff b..cubicCutoff b,
    cubicWeight s*cubicProjection b z s^3) ≤ cubicSpectrumConstant

def infiniteCubicSpectrum : Prop :=
  (∫⁻ z in Ioc (1/4:ℝ) (3/4), ∫⁻ s, ENNReal.ofReal (cubicInfiniteDensity z s)) ≤
    ENNReal.ofReal cubicSpectrumConstant

def blockCover : Prop :=
  ∀ {n m l : ℕ}, 0 < m → l*m ≤ n → ∀ {t d K : ℝ}, 0 ≤ t → 0 < d → 0 < K →
    d*m ≤ energy m t → (∫ x, Z m t x^3) ≤ K*(m:ℝ)^2 →
    hit t n ≤ 16/(d*m)+(1-d^2/(256*K))^l * hit t (n-l*m)

def nearSupportMoment : Prop :=
  ∀ {γ δ : ℝ}, 0 < γ → 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ a : ℝ,
    (n:ℝ)^(-1+γ) ≤ a → a ≤ (n:ℝ)^(-γ) → ∀ l : ℕ, δ*(n:ℝ) ≤ l → l ≤ n →
      IntervalIntegrable (fun t => ((n:ℝ)*tilt t*hit t l)^2) volume (1/2+a) (1/2+2*a) ∧
      (∫ t in (1/2+a)..(1/2+2*a), ((n:ℝ)*tilt t*hit t l)^2) ≤ C*a
end Paper

#audit_theorem Favard.exists_relative_square_increment_bound against Paper.squaredRelativeChange
#audit_theorem Favard.certified_interval_order_around_two_thirds against Paper.concreteExterior
#audit_theorem Favard.support_interval_discrepancy against Paper.supportDiscrepancy
#audit_theorem Favard.cubicSpectrum_finite against Paper.finiteCubicSpectrum
#audit_theorem Favard.cubicSpectrum_infinite_lintegral against Paper.infiniteCubicSpectrum
#audit_theorem Favard.exterior_block_support_bound against Paper.blockCover
#audit_theorem Favard.nearSupportMoment_power_window against Paper.nearSupportMoment
