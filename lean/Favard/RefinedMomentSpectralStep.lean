import Favard.RefinedMomentEnvelope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The positive test for the four-branch transfer at spectral power 5/2. -/
noncomputable section
namespace Favard

def refinedSpectrumTest (x : ℝ) : ℝ := 1 - (17/5000:ℝ)*Real.cos x

def refinedSpectrumWeight (x : ℝ) : ℝ := refinedSpectrumPoly ((Real.cos (x/2))^2)

theorem refinedSpectrumTest_pos (x : ℝ) : 0 < refinedSpectrumTest x := by
  unfold refinedSpectrumTest
  linarith [Real.cos_le_one x]

private def step (c : ℝ) : ℝ := refinedSpectrumPoly ((1+c)/2)*(1-(17/5000:ℝ)*c)

private theorem weight_test_eq (x : ℝ) : refinedSpectrumWeight x * refinedSpectrumTest x = step (Real.cos x) := by
  unfold refinedSpectrumWeight refinedSpectrumTest step
  rw [show Real.cos x = 2*(Real.cos (x/2))^2-1 by
    rw [← Real.cos_two_mul,show 2*(x/2)=x by ring]]
  rw [show (1+(2*(Real.cos (x/2))^2-1))/2=(Real.cos (x/2))^2 by ring]

/-- Exact cosine coefficients after the four-way averaging. The variable is the phase
of the first branch, so the output phase is four times the input phase. -/
theorem refinedSpectrum_quarter_identity (x : ℝ) :
    (refinedSpectrumWeight x * refinedSpectrumTest x +
      refinedSpectrumWeight (x+Real.pi/2) * refinedSpectrumTest (x+Real.pi/2) +
      refinedSpectrumWeight (x+Real.pi) * refinedSpectrumTest (x+Real.pi) +
      refinedSpectrumWeight (x+3*Real.pi/2) * refinedSpectrumTest (x+3*Real.pi/2))/4 =
    (21681457337509:ℝ)/64000000000000 -
      (73034449861:ℝ)/64000000000000 * Real.cos (4*x) := by
  have h₃ : Real.cos (x+3*Real.pi/2) = Real.sin x := by
    rw [show x+3*Real.pi/2=(x+Real.pi/2)+Real.pi by ring,
      Real.cos_add_pi, Real.cos_add_pi_div_two, neg_neg]
  have hfour : Real.cos (4*x)=8*(Real.cos x)^4-8*(Real.cos x)^2+1 := by
    rw [show 4*x=2*(2*x) by ring,Real.cos_two_mul,Real.cos_two_mul]
    ring
  have hsin : (Real.sin x)^2 = 1-(Real.cos x)^2 := by
    linarith [Real.sin_sq_add_cos_sq x]
  simp only [weight_test_eq,Real.cos_add_pi_div_two,Real.cos_add_pi,h₃,hfour]
  calc
    _ = (282844309:ℝ)/1600000000 +
        (132332679237:ℝ)/800000000000*((Real.cos x)^2+(Real.sin x)^2) -
        (36451979381:ℝ)/8000000000000*(((Real.cos x)^2)^2+((Real.sin x)^2)^2) -
        (43497033:ℝ)/8000000000000*(((Real.cos x)^2)^3+((Real.sin x)^2)^3) := by
          unfold step refinedSpectrumPoly
          ring
    _ = _ := by rw [hsin]; ring

/-- The positive test is a supersolution for the four-way average with multiplier
847/2500. The comparison holds at every phase. -/
theorem refinedSpectrum_quarter_gain (x : ℝ) :
    (refinedSpectrumWeight x * refinedSpectrumTest x +
      refinedSpectrumWeight (x+Real.pi/2) * refinedSpectrumTest (x+Real.pi/2) +
      refinedSpectrumWeight (x+Real.pi) * refinedSpectrumTest (x+Real.pi) +
      refinedSpectrumWeight (x+3*Real.pi/2) * refinedSpectrumTest (x+3*Real.pi/2))/4 ≤
    (847/2500:ℝ)*refinedSpectrumTest (4*x) := by
  rw [refinedSpectrum_quarter_identity,refinedSpectrumTest]
  linarith [Real.neg_one_le_cos (4*x), Real.cos_le_one (4*x)]

end Favard
