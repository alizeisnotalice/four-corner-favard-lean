import Favard.RateMajorant
import Favard.NearEnvelope

/-! A square-integrable envelope for the actual angular increments near the tiling slope. -/

noncomputable section
open MeasureTheory Set Filter
namespace Favard

/-- On sufficiently near shells, one envelope controls every finite normalized increment
and the reciprocal limiting increment. Its squared integral is at most a constant times
shell width. -/
theorem nearRate_L2 :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ a : ℝ, 0 < a → a ≤ 1/4 → a ≤ b →
      ∃ M : ℝ → ℝ,
        IntervalIntegrable (fun t => M t^2) volume (1/2+a) (1/2+2*a) ∧
        (∫ t in (1/2+a)..(1/2+2*a), M t^2) ≤ C*a ∧
        ∀ᵐ t ∂volume.restrict (Ioc (1/2+a) (1/2+2*a)),
          0 < limitingRate t ∧ 1 ≤ M t ∧ tilt t / limitingRate t ≤ M t ∧
            ∀ i : ℕ, energyIncrement i t / tilt t ≤ M t := by
  obtain ⟨θ, W, hθ₀, hθ₁, hW, hW₀, htail⟩ := angular_rate_majorant
  let δ := -Real.log θ/2
  have hδ : 0 < δ := div_pos (neg_pos.mpr (Real.log_neg hθ₀ hθ₁)) (by norm_num)
  let B := ∫ t in Ioc (1/2:ℝ) 1, W t
  have hB : 0 ≤ B := integral_nonneg hW₀
  let C := nearEnvelopeConstant δ * (1 + B)
  have hCδ : 0 < nearEnvelopeConstant δ := by unfold nearEnvelopeConstant; positivity
  refine ⟨min (1/96) (δ/192), C, lt_min (by norm_num) (by positivity),
    mul_pos hCδ (by linarith), ?_⟩
  intro a ha ha₁ hab
  have ha₀ := hab.trans (min_le_left (1/96 : ℝ) (δ/192))
  have haδ := hab.trans (min_le_right (1/96 : ℝ) (δ/192))
  let l := 1/2+a
  let u := 1/2+2*a
  let S := Ioc l u
  let M (t : ℝ) := nearEnvelope δ a (W t)
  have hlu : l ≤ u := by dsimp [l, u]; linarith
  have hS : S ⊆ Ioc (1/2 : ℝ) 1 :=
    Ioc_subset_Ioc (by dsimp [l]; linarith) (by dsimp [u]; linarith)
  have hWs : IntegrableOn W S := hW.mono_set hS
  have hWI : IntervalIntegrable W volume l u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlu).mpr hWs
  have hMI : IntervalIntegrable (fun t => M t^2) volume l u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlu).mpr
      (integrableOn_nearEnvelope_sq hδ ha ha₀ haδ measure_Ioc_lt_top.ne hWs (ae_of_all _ hW₀))
  refine ⟨M, hMI, ?_, ?_⟩
  · have hWs_le : (∫ t in l..u, W t) ≤ B := by
      rw [intervalIntegral.integral_of_le hlu]
      exact setIntegral_mono_set hW (ae_of_all _ hW₀) hS.eventuallySubset
    have h₁ : IntervalIntegrable (fun _ => (1:ℝ)) volume l u := intervalIntegrable_const
    have hdom : IntervalIntegrable (fun t => nearEnvelopeConstant δ * (1 + a*W t)) volume l u :=
      (h₁.add (hWI.const_mul a)).const_mul _
    calc
      _ ≤ ∫ t in l..u, nearEnvelopeConstant δ * (1 + a*W t) :=
        intervalIntegral.integral_mono_on hlu hMI hdom
          (fun t _ => nearEnvelope_sq_le hδ ha ha₀ haδ (hW₀ t))
      _ = nearEnvelopeConstant δ * (a + a*(∫ t in l..u, W t)) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h₁ (hWI.const_mul a),
          integral_one, intervalIntegral.integral_const_mul]
        dsimp [l, u]
        ring
      _ ≤ nearEnvelopeConstant δ * (a+a*B) := mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hWs_le ha.le)) hCδ.le
      _ = C*a := by dsimp [C]; ring
  · have htS := htail.filter_mono (ae_mono (Measure.restrict_mono_set volume hS))
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet S), htS] with t ht h
    have htI := hS ht
    have hl : 1/2 + a < t := ht.1
    have hu : t ≤ 1/2 + 2*a := ht.2
    have hden : 0 < 1+t := by linarith [htI.1]
    have hp₀ : a/2 ≤ (t-1/2)/(1+t) := (le_div_iff₀ hden).mpr (by
      nlinarith only [hl, mul_nonneg ha.le (sub_nonneg.mpr htI.2)])
    have hp₁ : (t-1/2)/(1+t) ≤ 2*a := (div_le_iff₀ hden).mpr (by
      nlinarith only [hu, mul_nonneg ha.le (show 0 ≤ t by linarith [htI.1])])
    obtain ⟨hM, hD, hfinite, hrec, _⟩ :=
      nearEnvelope_energyIncrement htI.1.le htI.2 hθ₀ hθ₁ ha ha₀ haδ hp₀ hp₁ (hW₀ t)
        (fun m => (h m).1) (fun m => (h m).2)
    exact ⟨hD, hM, hrec, hfinite⟩

end Favard
