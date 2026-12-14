import Favard.DelayError
import Favard.NearRate
import Favard.MomentReduction

noncomputable section
open MeasureTheory Set Filter
namespace Favard

theorem nearRateControl_of_localized (h : localizedErrorLaw) : nearRateControl := by
  obtain ⟨b,C,hb,hC,hlen⟩ := nearRate_L2
  obtain ⟨B,hB,hcost⟩ := delay_error_of_localized h
  refine ⟨b,max C B,hb,hC.trans_le (le_max_left _ _),?_⟩
  intro n hn a ha ha' hab
  obtain ⟨M,hMi,hMs,hM⟩ := hlen a ha ha' hab
  obtain ⟨e,hei,hes,he⟩ := hcost n hn
  have hlu : 1/2+a ≤ 1/2+2*a := by linarith
  have hsub : Ioc (1/2+a) (1/2+2*a) ⊆ Ioc (1/2:ℝ) 1 :=
    Ioc_subset_Ioc (by linarith) (by linarith)
  refine ⟨limitingRate,M,e,hMi,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlu).mpr (hei.mono_set hsub),
    hMs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ha.le),?_,?_⟩
  · rw [intervalIntegral.integral_of_le hlu]
    have he' := setIntegral_mono_set hei (he.mono (fun _ ht => ht.1)) hsub.eventuallySubset
    exact (mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg n)).trans (hes.trans (le_max_right _ _))
  · filter_upwards [hM, he.filter_mono (ae_mono (Measure.restrict_mono_set volume hsub))] with t ht ht'
    exact ⟨ht'.1,ht.1,ht.2.1,ht.2.2.1,fun i _ => ht.2.2.2 i,ht'.2 ht.1⟩

theorem nearShellBound_of_localized (h : localizedErrorLaw) : nearShellBound :=
  nearShellBound_of_rate_control (nearRateControl_of_localized h)

end Favard
