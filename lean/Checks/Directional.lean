import LeanTheoremAudit
import Favard

open Favard MeasureTheory Set
namespace Paper
def shiftKernel : Prop :=
  ∀ (k : ℕ) {t : ℝ}, 1/2 ≤ t → t ≤ 1 →
    (energy (k+1) t - energy k t)/2 = (1/(4*kernelScale k))*kernelAverage k
      (fun A B => max (1-|(A-t*B)/(kernelScale k*(1+t))|) 0)

def ratioWindow : Prop :=
  ∀ (m : ℕ) (x s : ℝ), 0 ≤ s →
    kernelAverage m (fun A B => if A/(A+B) ∈ Icc x (x+s) then 1 else 0) ≤
      56*(s+(1/4:ℝ)^m)^(Real.log (8/3)/Real.log 4)

def spectralBins : Prop :=
  ∀ (l N : ℕ), 0 < N → ∀ a : ℝ,
    (∑ i ∈ Finset.range N, unitSquareMax (digitFourier l) (a+i)) ≤
      (32/3)*(1+(2*Real.pi)^2)*N*(min (N:ℝ) (4^l))^(-(Real.log (8/3)/Real.log 4))

def stopCover : Prop :=
  ∀ (n : ℕ) {t V : ℝ}, 0 ≤ t → 1 ≤ V → slopeLength (2*n) t / (1+t) ≤
    7/V + (slopeLength n t / (1+t)) *
      ∫ x, stopCutoff (firstHeavy (projectionLaw t) V n) x ∂projectionLaw t
end Paper

#audit_theorem Favard.energyIncrement_eq_kernelAverage against Paper.shiftKernel
#audit_theorem Favard.kernelAverage_ratio_interval against Paper.ratioWindow
#audit_theorem Favard.digitFourier_bins_power against Paper.spectralBins
#audit_theorem Favard.firstHeavy_cover against Paper.stopCover
