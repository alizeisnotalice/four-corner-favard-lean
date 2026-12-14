import Favard.SignedTripleChart
import Favard.SignedSpectrum

/-! Exact and frozen versions of the signed residual test in the triple chart. -/
noncomputable section
namespace Favard.TripleGeometry

def chartPulseProduct (e₁ e₂ e₃ : Bool) (p v₁ v₂ v₃ : ℝ) :=
  signedResidualPulse e₁ p v₁ * signedResidualPulse e₂ p v₂ * signedResidualPulse e₃ p v₃

def signedChartTest (g q : ℝ) (X Y : Axis) (w : ℝ → ℝ) (e₁ e₂ e₃ : Bool) (v : ℝ × ℝ) :=
  let z := angle g q X Y v
  w z/S g X Y * chartPulseProduct e₁ e₂ e₃ (chartPulseParameter z) v.1 (middle g q X Y v) v.2

def signedChartFrozenTest (g q d : ℝ) (x y : Axis) (tx ty : Tail) (w : ℝ → ℝ)
    (e₁ e₂ e₃ : Bool) (v : ℝ × ℝ) :=
  w (zZero g x y)/S g x y *
    chartPulseProduct e₁ e₂ e₃ (chartPulseParameter (zZero g x y)) v.1
      (frozenMiddle g q d x y tx ty v) v.2

end Favard.TripleGeometry
