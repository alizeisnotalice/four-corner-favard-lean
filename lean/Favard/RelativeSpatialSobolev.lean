import Favard.RelativeSpatial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Fixed-space, one-dimensional Sobolev control on the angular bin. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal Interval
namespace Favard

private theorem bin_sq_integral_abs {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (h₁ : IntegrableOn (fun x => |f x|) (Icc a b))
    (h₂ : IntegrableOn (fun x => f x^2) (Icc a b)) :
    (∫ x in Icc a b, |f x|)^2 ≤ (b-a)*∫ x in Icc a b, f x^2 := by
  let D := ∫ x in Icc a b, |f x|
  let L := b-a
  have hL : 0 < L := sub_pos.mpr hab
  have hint : 0 ≤ ∫ x in Icc a b, f x^2-(2*D/L)*|f x|+(D/L)^2 :=
    integral_nonneg (f := fun x => f x^2-(2*D/L)*|f x|+(D/L)^2) fun x => by
      change (0:ℝ) ≤ f x^2 - (2*D/L)*|f x| + (D/L)^2
      rw [← sq_abs (f x), show |f x|^2-2*D/L*|f x|+(D/L)^2 = (|f x|-D/L)^2 by ring]
      exact sq_nonneg _
  rw [integral_add (h₂.sub' (h₁.const_mul (2*D/L))) (integrableOn_const measure_Icc_lt_top.ne),
    integral_sub h₂ (h₁.const_mul _), integral_const_mul, setIntegral_const,
    Real.volume_real_Icc_of_le hab.le, smul_eq_mul] at hint
  change 0 ≤ (∫ x in Icc a b, f x^2) - 2*D/L*D + L*(D/L)^2 at hint
  field_simp [hL.ne'] at hint
  change D^2 ≤ L*_
  nlinarith [mul_self_pos.mpr hL.ne']

/-- Point evaluation is bounded by twice the bin's average energy plus
twice its length times its derivative energy. Endpoints are included. -/
theorem relative_bin_sobolev {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    {a b y : ℝ} (hab : a < b) (hy : y ∈ Icc a b) :
    (b-a)*f y^2 ≤ 2*(∫ z in Icc a b, f z^2) +
      2*(b-a)^2*∫ z in Icc a b, deriv f z^2 := by
  have h₁ : IntegrableOn (fun z => |deriv f z|) (Icc a b) := by
    apply IntegrableOn.of_bound measure_Icc_lt_top (continuous_abs.measurable.comp (measurable_deriv f)).aestronglyMeasurable (K:ℝ)
    exact Eventually.of_forall fun z => by simpa using (norm_deriv_le_of_lipschitz (x₀ := z) hf)
  have h₂ : IntegrableOn (fun z => deriv f z^2) (Icc a b) := by
    apply IntegrableOn.of_bound measure_Icc_lt_top ((measurable_deriv f).pow_const 2).aestronglyMeasurable ((K:ℝ)^2)
    exact Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (deriv f z)), sq_abs] using pow_le_pow_left₀ (norm_nonneg (deriv f z))
        (norm_deriv_le_of_lipschitz (x₀ := z) hf) 2
  let D := ∫ z in Icc a b, |deriv f z|
  have hD := bin_sq_integral_abs hab h₁ h₂
  have hDz : 0 ≤ D := integral_nonneg fun z => abs_nonneg _
  have hev (z : ℝ) (hz : z ∈ Icc a b) : f y^2 ≤ 2*f z^2 + 2*D^2 := by
    have hac : AbsolutelyContinuousOnInterval f z y := hf.lipschitzOnWith.absolutelyContinuousOnInterval
    have h := intervalIntegral.norm_integral_le_integral_norm_uIoc (f := deriv f)
      (a := z) (b := y) (μ := volume)
    rw [hac.integral_deriv_eq_sub] at h
    have hs : (∫ x in uIoc z y, |deriv f x|) ≤ D :=
      setIntegral_mono_set h₁ (Eventually.of_forall (fun _ => abs_nonneg _))
        (Eventually.of_forall (uIoc_subset_uIcc.trans (uIcc_subset_Icc hz hy)))
    have hdiff : |f y - f z| ≤ D := (by simpa [Real.norm_eq_abs] using h : |f y-f z| ≤ _).trans hs
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    rw [sq_abs] at hsq
    nlinarith [sq_nonneg (f y - 2*f z)]
  have hf₂ : IntegrableOn (fun z => f z^2) (Icc a b) := (hf.continuous.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hI := setIntegral_mono_on (integrableOn_const (C := f y^2) measure_Icc_lt_top.ne)
    ((hf₂.const_mul 2).add (integrableOn_const (C := 2*D^2) measure_Icc_lt_top.ne)) measurableSet_Icc hev
  change (∫ _ : ℝ in Icc a b, f y^2) ≤ ∫ z in Icc a b, 2*f z^2+2*D^2 at hI
  rw [integral_add (hf₂.const_mul 2) (integrableOn_const measure_Icc_lt_top.ne), integral_const_mul,
    setIntegral_const,setIntegral_const,Real.volume_real_Icc_of_le hab.le] at hI
  simp only [smul_eq_mul] at hI
  change D^2 ≤ (b-a)*_ at hD
  nlinarith [mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr hab.le)]

end Favard
