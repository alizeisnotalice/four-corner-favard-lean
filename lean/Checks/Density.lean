import LeanTheoremAudit
import Favard

open Favard Set MeasureTheory Filter Topology
namespace Paper
def densityConclusion : Prop :=
  IntegrableOn limitingRate (Ioc (1/2:ℝ) 1) ∧
  (∀ᵐ t ∂volume.restrict (Ioc (1/2:ℝ) 1),
    Tendsto (fun k => (energy (k+1) t - energy k t)/2) atTop (𝓝 (limitingRate t))) ∧
  ∀ k : ℕ, (∫ t in Ioc (1/2:ℝ) 1, |(energy (k+1) t-energy k t)/2 - limitingRate t|) ≤
    (4*variationConstant)/(1-densityRatio)*densityRatio^k

def spectralEnergy : Prop :=
  ∀ {l m : ℕ}, l ≤ m →
  (∫ s, kernelAverage m (fun A B =>
    ‖frozenSymbol (l+1) (A/(A+B)) s-frozenSymbol l (A/(A+B)) s‖^2)) ≤
    symbolEnergyConstant*(27/32:ℝ)^l

def terminalEnergy : Prop :=
  ∀ (n r : ℕ) {t V : ℝ}, 0 ≤ t → 1 ≤ V →
    (∫ x, stopCutoff (firstHeavy (projectionLaw t) V n) x * (Z (r+n+1) t x)^2) ≤
      6*V*energy (r+1) t
end Paper

#audit_theorem Favard.angular_density_convergence against Paper.densityConclusion
#audit_theorem Favard.integral_symbolEnergy_average_bound against Paper.spectralEnergy
#audit_theorem Favard.firstHeavy_terminal_energy against Paper.terminalEnergy
