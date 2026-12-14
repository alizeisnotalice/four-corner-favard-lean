import Favard.SignedSpectrum
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A unit-mass smooth mollifier and the six individual endpoint error bumps
for any of the three-term signed or unsigned residual tests. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Convolution ContDiff
namespace Favard

def signedUnitBump : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
def signedWideBump : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
def signedMollifier (u x : ℝ) : ℝ := u⁻¹ * signedUnitBump.normed volume (x/u)
def signedEndpointBump (u a x : ℝ) : ℝ := signedWideBump ((x-a)/u)
def signedMollifiedPulse (e : Bool) (p u : ℝ) :=
  signedMollifier u ⋆[ContinuousLinearMap.lsmul ℝ ℝ] signedResidualPulse e p

def signedEndpointSum (u p x : ℝ) : ℝ :=
  (signedEndpointBump u (1/2-p/2) x + signedEndpointBump u (1/2+p/2) x) +
  (signedEndpointBump u (1/4) x + signedEndpointBump u (1/4+p/2) x) +
  (signedEndpointBump u (3/4-p/2) x + signedEndpointBump u (3/4) x)

theorem signedMollifier_nonneg {u : ℝ} (hu : 0 < u) (x : ℝ) : 0 ≤ signedMollifier u x :=
  mul_nonneg (inv_nonneg.mpr hu.le) (signedUnitBump.nonneg_normed _)

theorem signedMollifier_mass {u : ℝ} (hu : 0 < u) : (∫ x, signedMollifier u x) = 1 := by
  unfold signedMollifier
  rw [integral_const_mul,Measure.integral_comp_div,signedUnitBump.integral_normed,
    abs_of_pos hu, smul_eq_mul, mul_one, inv_mul_cancel₀ hu.ne']

theorem signedMollifier_support {u : ℝ} (hu : 0 < u) :
    Function.support (signedMollifier u) ⊆ Metric.ball (0:ℝ) u := by
  intro x hx
  have hn : signedUnitBump.normed volume (x/u) ≠ 0 :=
    right_ne_zero_of_mul (show u⁻¹ * signedUnitBump.normed volume (x/u) ≠ 0 from hx)
  change x/u ∈ Function.support (signedUnitBump.normed volume) at hn
  rw [signedUnitBump.support_normed_eq,Metric.mem_ball,Real.dist_eq,sub_zero,abs_div,abs_of_pos hu] at hn
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  exact (div_lt_one hu).mp hn

theorem signedMollifier_smooth (u : ℝ) : ContDiff ℝ ∞ (signedMollifier u) :=
  contDiff_const.mul (signedUnitBump.contDiff_normed.comp (contDiff_id.div_const u))

theorem signedMollifier_compact {u : ℝ} (hu : 0 < u) : HasCompactSupport (signedMollifier u) :=
  HasCompactSupport.intro (isCompact_closedBall (0:ℝ) u) (fun x hx =>
    Function.notMem_support.mp fun h => hx (Metric.ball_subset_closedBall (signedMollifier_support hu h)))

theorem signedMollifiedPulse_smooth (e : Bool) (p : ℝ) {u : ℝ} (hu : 0 < u) :
    ContDiff ℝ ∞ (signedMollifiedPulse e p u) :=
  (signedMollifier_compact hu).contDiff_convolution_left _ (signedMollifier_smooth u)
    (signedResidualPulse_integrable e p).locallyIntegrable

theorem signedEndpointBump_nonneg (u a x : ℝ) : 0 ≤ signedEndpointBump u a x := signedWideBump.nonneg

theorem signedEndpointBump_one {u a x : ℝ} (hu : 0 < u) (hx : |x-a| ≤ u) :
    signedEndpointBump u a x = 1 := by
  apply signedWideBump.one_of_mem_closedBall
  change dist ((x-a)/u) 0 ≤ 1
  rwa [Real.dist_eq,sub_zero,abs_div,abs_of_pos hu,div_le_one hu]

theorem signedEndpointBump_off {u a x : ℝ} (hu : 0 < u) (hx : 2*u ≤ |x-a|) :
    signedEndpointBump u a x = 0 := by
  apply signedWideBump.zero_of_le_dist
  change 2 ≤ dist ((x-a)/u) 0
  rwa [Real.dist_eq,sub_zero,abs_div,abs_of_pos hu,le_div_iff₀ hu]

private theorem signedBand_shift {u x y : ℝ} (hu : 0 < u) (hy : |y-x| < u) (a b : ℝ) :
    |changeBand a b y-changeBand a b x| ≤ signedEndpointBump u a x + signedEndpointBump u b x := by
  have h₁ := signedEndpointBump_nonneg u a x
  have h₂ := signedEndpointBump_nonneg u b x
  have hdiff : |changeBand a b y-changeBand a b x| ≤ 1 := by
    by_cases hx : x ∈ Ioc a b <;> by_cases hy : y ∈ Ioc a b <;> norm_num [changeBand,hx,hy]
  by_cases hxa : |x-a| ≤ u
  · rw [signedEndpointBump_one hu hxa]
    linarith
  by_cases hxb : |x-b| ≤ u
  · rw [signedEndpointBump_one hu hxb]
    linarith
  have hh : ∀ c : ℝ, ¬ |x-c| ≤ u → (c < x ↔ c < y) := by
    intro c hc
    rcases abs_lt.mp hy with ⟨hL,hR⟩
    rcases lt_or_ge x c with h | h
    · rw [abs_of_neg (sub_neg.mpr h)] at hc
      constructor <;> intro h' <;> linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hc
      constructor <;> intro h' <;> linarith
  have he : x ∈ Ioc a b ↔ y ∈ Ioc a b := by
    simp only [mem_Ioc,← not_lt (a:=b)]
    exact and_congr (hh a hxa) (not_congr (hh b hxb))
  simp [changeBand,Set.indicator,he,add_nonneg h₁ h₂]

/-- Pointwise discrepancy, including values at the half-open pulse endpoints. -/
theorem signedMollifier_sandwich (e : Bool) (p : ℝ) {u : ℝ} (hu : 0 < u) (x : ℝ) :
    |signedMollifiedPulse e p u x-signedResidualPulse e p x| ≤ signedEndpointSum u p x := by
  have hnn : 0 ≤ signedEndpointSum u p x := by
    unfold signedEndpointSum
    repeat' first | apply add_nonneg | exact signedEndpointBump_nonneg _ _ _
  have h := dist_convolution_le (μ := volume) (x₀ := x) (z₀ := signedResidualPulse e p x) hnn
    (signedMollifier_support hu) (signedMollifier_nonneg hu) (signedMollifier_mass hu)
    (signedResidualPulse_integrable e p).aestronglyMeasurable
  apply h
  intro y hy
  rw [Metric.mem_ball, Real.dist_eq] at hy
  obtain ⟨h₁,h₂⟩ := abs_le.mp (signedBand_shift hu hy (1/2-p/2) (1/2+p/2))
  obtain ⟨h₃,h₄⟩ := abs_le.mp (signedBand_shift hu hy (1/4) (1/4+p/2))
  obtain ⟨h₅,h₆⟩ := abs_le.mp (signedBand_shift hu hy (3/4-p/2) (3/4))
  rw [Real.dist_eq]
  apply abs_le.mpr
  cases e <;> simp only [signedResidualPulse, birthPulse, deathPulse, Bool.false_eq_true, ↓reduceIte,
    signedEndpointSum] <;> constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

end Favard
