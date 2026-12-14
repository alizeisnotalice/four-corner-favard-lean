import Favard.SignedSpectrumLaw

/-! The uniform angular majorant for the finite frozen law in (7). -/
noncomputable section
open MeasureTheory Set
namespace Favard

theorem cubicAngularMass_nonneg (b : ℕ) (z : ℝ) : 0 ≤ cubicAngularMass b z := by
  have hK : 0 ≤ cubicCutoff b := by unfold cubicCutoff; positivity
  unfold cubicAngularMass
  exact intervalIntegral.integral_nonneg (by linarith) fun s _ => cubicIntegrand_nonneg b z s

theorem cubicAngularMass_measurable (b : ℕ) : Measurable (cubicAngularMass b) := by
  have hK : 0 ≤ cubicCutoff b := by unfold cubicCutoff; positivity
  have h := (cubicIntegrand_continuous b).measurable.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (-cubicCutoff b) (cubicCutoff b)))
  change Measurable (fun z => cubicAngularMass b z)
  simpa only [cubicAngularMass, weightedCube, cubicIntegrand, Function.uncurry_apply_pair,
    intervalIntegral.integral_of_le (show -cubicCutoff b ≤ cubicCutoff b by linarith)] using h.measurable

theorem cubicAngularMass_integrable (b : ℕ) : IntegrableOn (cubicAngularMass b) (Icc (1/4:ℝ) (3/4)) := by
  have hK : 0 ≤ cubicCutoff b := by unfold cubicCutoff; positivity
  have hi := (cubicIntegrand_continuous b).continuousOn.integrableOn_compact (μ := volume)
    ((isCompact_Icc (a := (1/4:ℝ)) (b := 3/4)).prod (isCompact_Icc (a := -cubicCutoff b) (b := cubicCutoff b)))
  have hi' := hi.mono_set (Set.prod_mono (subset_refl _) Ioc_subset_Icc_self)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi'
  change IntegrableOn (fun z => cubicAngularMass b z) _
  simpa only [IntegrableOn, cubicAngularMass, weightedCube, cubicIntegrand, Function.uncurry_apply_pair,
    intervalIntegral.integral_of_le (show -cubicCutoff b ≤ cubicCutoff b by linarith)] using hi'.integral_prod_left

theorem cubicAngularMass_integral (b : ℕ) :
    (∫ z in Icc (1/4:ℝ) (3/4), cubicAngularMass b z) ≤ cubicSpectrumConstant := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1/4:ℝ) ≤ 3/4)]
  exact cubicSpectrum_finite b

namespace TripleGeometry

/-- The frozen mass can be bounded by the average of one common function
on the full window of angles associated with a prefix. -/
theorem signedLowMass_chart_window (b k : ℕ) {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1/4)
    {x y : Axis} (hx : x.Admissible g) (hy : y.Admissible g)
    {d : ℝ} (hd : 0 < d) (hscale : d ≤ 64*((4:ℝ)^b)^(-3:ℝ))
    (hwin : Icc (zZero g x y-d) (zZero g x y+d) ⊆ Icc (1/4:ℝ) (3/4)) :
    (1+signedLowMass ((4:ℝ)^b) (frozenTailCharacteristic b b (k+b) 1 (-(1-g*r g x y)) (-r g x y) (zZero g x y))) ≤
      (∫ z in Icc (zZero g x y-d) (zZero g x y+d), 4*cubicAngularMass b z + (1+3072*Real.pi))/(2*d) := by
  let c := zZero g x y
  let W := Icc (c-d) (c+d)
  let B := signedLowMass ((4:ℝ)^b) (frozenTailCharacteristic b b (k+b) 1 (-(1-g*r g x y)) (-r g x y) c)
  have hW : MeasurableSet W := measurableSet_Icc
  have hi : IntegrableOn (fun z => 4*cubicAngularMass b z+(1+3072*Real.pi)) W :=
    ((cubicAngularMass_integrable b).mono_set hwin |>.const_mul 4).add (integrable_const _)
  apply (le_div_iff₀ (by positivity : 0 < 2*d)).mpr
  have h := setIntegral_mono_on (μ := volume) (s := W) (f := fun _ => 1+B) (integrable_const _) hi hW
    (fun z hz => by
      have hz' : |zZero g x y-z| ≤ d := by
        rw [abs_le]
        exact ⟨by linarith [hz.2],by linarith [hz.1]⟩
      have h := signedLowMass_chart_near b k hg hg' hx hy hscale hz'
      change B ≤ 4*cubicAngularMass b z + 3072*Real.pi at h
      linarith only [h])
  rw [setIntegral_const, smul_eq_mul] at h
  change volume.real (Icc (c-d) (c+d))*(1+B) ≤ _ at h
  rw [Real.volume_real_Icc_of_le (by linarith : c-d ≤ c+d)] at h
  change (1+B)*(2*d) ≤ _
  convert h using 1 <;> ring

end TripleGeometry
end Favard
