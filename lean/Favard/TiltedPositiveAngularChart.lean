import Favard.TiltedPositiveAngularMarkov
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! The normalized-angle cover and exceptional budget transfer to the actual slope. -/

noncomputable section
open MeasureTheory Set
namespace Favard.TiltedPositiveAngular
open Favard.BalancedSchedule

def endpointSlope (U : ℝ) : ℝ := U/(3-U)

theorem endpointSlope_normShift {t : ℝ} (ht : t ∈ Icc (1/2 : ℝ) 1) :
    endpointSlope (normShift t) = t := by
  have hd : 0 < 1+t := by linarith only [ht.1]
  have hd' : 0 < 3-3*t/(1+t) := by
    have h := (div_lt_iff₀ hd).mpr (show 3*t < 3*(1+t) by linarith)
    linarith
  unfold endpointSlope normShift
  field_simp [hd.ne', hd'.ne']
  ring

theorem endpointSlope_lipschitz : LipschitzOnWith 2 endpointSlope strip := by
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  have hd : 0 < 3-u := by linarith only [hu.2]
  have hd' : 0 < 3-v := by linarith only [hv.2]
  have hprod : 0 < (3-u)*(3-v) := mul_pos hd hd'
  have hprod' : (3/2:ℝ)*(3/2) ≤ (3-u)*(3-v) := mul_le_mul
    (by linarith only [hu.2]) (by linarith only [hv.2]) (by norm_num) hd.le
  have he : endpointSlope u - endpointSlope v = (3/((3-u)*(3-v)))*(u-v) := by
    unfold endpointSlope
    field_simp [hd.ne', hd'.ne']
    ring
  rw [Real.dist_eq, Real.dist_eq, he, abs_mul, abs_of_pos (div_pos (by norm_num) hprod)]
  have hb : 3 / _ ≤ (2:ℝ) := (div_le_iff₀ hprod).mpr (by linarith only [hprod'])
  exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)

theorem normShift_lipschitz : LipschitzOnWith 2 normShift (Icc (1/2 : ℝ) 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht s hs
  have hd : 0 < 1+t := by linarith only [ht.1]
  have hd' : 0 < 1+s := by linarith only [hs.1]
  have hprod : 0 < (1+t)*(1+s) := mul_pos hd hd'
  have hprod' : (3/2:ℝ)*(3/2) ≤ (1+t)*(1+s) := mul_le_mul
    (by linarith only [ht.1]) (by linarith only [hs.1]) (by norm_num) hd.le
  have he : normShift t - normShift s = (3/((1+t)*(1+s)))*(t-s) := by
    unfold normShift
    field_simp [hd.ne', hd'.ne']
    ring
  rw [Real.dist_eq, Real.dist_eq, he, abs_mul, abs_of_pos (div_pos (by norm_num) hprod)]
  have hb : 3 / _ ≤ (2:ℝ) := (div_le_iff₀ hprod).mpr (by linarith only [hprod'])
  exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)

private theorem real_image_le {f : ℝ → ℝ} {S : Set ℝ} (h : LipschitzOnWith 2 f S)
    (hS : volume S ≠ ⊤) :
    volume.real (f '' S) ≤ 2 * volume.real S := by
  have hi := h.hausdorffMeasure_image_le (d := 1) zero_le_one
  have hi' : volume (f '' S) ≤ 2 * volume S := by simpa using hi
  have h₀ : (2:ENNReal) * volume S ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hS
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofNat] using
    ENNReal.toReal_mono h₀ hi'

theorem normShift_image_volume_le {S : Set ℝ} (hS : S ⊆ Icc (1/2 : ℝ) 1) :
    volume.real (normShift '' S) ≤ 2 * volume.real S :=
  real_image_le (normShift_lipschitz.mono hS)
    ((measure_mono hS).trans_lt isCompact_Icc.measure_lt_top).ne

theorem endpointSlope_image_volume_le {U : Set ℝ} (hU : U ⊆ strip) :
    volume.real (endpointSlope '' U) ≤ 2 * volume.real U :=
  real_image_le (endpointSlope_lipschitz.mono hU)
    ((measure_mono hU).trans_lt isCompact_Icc.measure_lt_top).ne

/-- The normalized exceptional-budget bound, transported back to the actual
slope on the chart's part of a layer. -/
theorem historyR_actual_bad_le (P : List ℤ) (h : ℤ) (b : ℕ) (cut : ℝ)
    {S J : Set ℝ} (hS : S ⊆ strip) (hJ : J ⊆ Icc (1/2 : ℝ) 1)
    (hJM : MeasurableSet J) :
    (volume.restrict J).real {t | normShift t ∈ S ∧ cut < historyR P h b t} ≤
      2 * volume.real {U ∈ S | cut < historyRU P h b U} := by
  let bad := {U ∈ S | cut < historyRU P h b U}
  have hbS : bad ⊆ S := fun _ hx => hx.1
  have himage : endpointSlope '' bad ⊆ Icc (1/2:ℝ) 1 := by
    intro t ht
    obtain ⟨U,hU,rfl⟩ := ht
    have hU' := hS (hbS hU)
    have hd : 0 < 3-U := by linarith only [hU'.2]
    exact ⟨(le_div_iff₀ hd).mpr (by linarith only [hU'.1]),
      (div_le_iff₀ hd).mpr (by linarith only [hU'.2])⟩
  have hfin : volume (endpointSlope '' bad) ≠ ⊤ :=
    ((measure_mono himage).trans_lt isCompact_Icc.measure_lt_top).ne
  rw [measureReal_restrict_apply' hJM]
  refine (measureReal_mono (s₂ := endpointSlope '' bad) ?_ hfin).trans
    (endpointSlope_image_volume_le (hbS.trans hS))
  rintro t ⟨⟨htu,hbad⟩,ht⟩
  exact ⟨normShift t, ⟨htu, (historyRU_normShift P h b t).symm ▸ hbad⟩,
    endpointSlope_normShift (hJ ht)⟩

end Favard.TiltedPositiveAngular

#print axioms Favard.TiltedPositiveAngular.historyR_actual_bad_le
