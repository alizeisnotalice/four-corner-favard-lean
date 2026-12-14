import Favard.CompactRoutes
noncomputable section
open MeasureTheory Set
namespace Favard

private theorem shift_order {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : normShift x ≤ normShift y := by
  unfold normShift
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith only [hxy]

private theorem inverse_shift_order {u v : ℝ} (h : u ≤ v) (hv : v < 3) :
    u/(3-u) ≤ v/(3-v) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith only [h]

/-- A proof valid on every compact restriction of a row supplies a rate majorant
on its entire assigned portion after the cut at c, including all endpoints. -/
theorem patchRateBound_of_row_intervals {c : ℝ} (hc : 1/2 < c) (b : Cover.Band) (r : Cover.Row)
    (h : ∀ a d : ℝ, 1/2 < a → a ≤ d → d ≤ 1 → (∀ t ∈ Icc a d, r.On (normShift t)) →
      exteriorRateBound a d) : patchRateBound (rowSlopeSet c b r) := by
  classical
  by_cases hne : (rowSlopeSet c b r).Nonempty
  · obtain ⟨t₀,ht₀⟩ := hne
    have ht₀' : t₀ ∈ Ioc c 1 := ht₀.1
    have hr₀ : r.On (normShift t₀) := ht₀.2.2
    let u := max (normShift c) r.ends.1.val
    let v := min (3/2:ℝ) r.ends.2.val
    let a := u/(3-u)
    let d := v/(3-v)
    have hsc := (Cover.witnessed_iff _).mp (Cover.cover_t hc.le (ht₀'.1.le.trans ht₀'.2))
    have hs₀ := (Cover.witnessed_iff _).mp (Cover.cover_t (hc.trans ht₀'.1).le ht₀'.2)
    have hu : 1 ≤ u := hsc.1.trans (le_max_left _ _)
    have hv : v ≤ 3/2 := min_le_left _ _
    have huv : u ≤ v := (max_le (shift_order (by linarith) ht₀'.1.le) hr₀.1).trans (le_min hs₀.2 hr₀.2)
    have hA := Cover.inverse_u hu (huv.trans hv)
    have hD := Cover.inverse_u (hu.trans huv) hv
    have had : a ≤ d := inverse_shift_order huv (by linarith)
    have hca : c ≤ a := by
      rw [← Cover.inverse_t hc.le]
      exact inverse_shift_order (le_max_left _ _) (by linarith)
    have hJ : ∀ t ∈ Icc a d, r.On (normShift t) := by
      intro t ht
      have h1 : normShift a ≤ normShift t := shift_order (by linarith [hA.1] : 0 ≤ a) ht.1
      have h2 : normShift t ≤ normShift d := shift_order (by linarith [ht.1,hA.1] : 0 ≤ t) ht.2
      exact ⟨(le_max_right _ _).trans ((show normShift a = u from hA.2.2) ▸ h1),
        ((show normShift d = v from hD.2.2) ▸ h2).trans (min_le_right _ _)⟩
    have hI : patchRateBound (Icc a d) := by
      have hi : patchRateBound (Ioc a d) := h a d (hc.trans_le hca) had hD.2.1 hJ
      unfold patchRateBound at *
      simpa only [IntegrableOn, Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ:=volume) (a:=a) (b:=d))] using hi
    apply patchRateBound_mono _ hI
    intro t ht
    have hct : t ∈ Ioc c 1 := ht.1
    have hrt : r.On (normShift t) := ht.2.2
    have hs := (Cover.witnessed_iff _).mp (Cover.cover_t (hc.trans hct.1).le hct.2)
    have h1 : u ≤ normShift t := max_le (shift_order (by linarith) hct.1.le) hrt.1
    have h2 : normShift t ≤ v := le_min hs.2 hrt.2
    have hinv : normShift t/(3-normShift t) = t := Cover.inverse_t (hc.trans hct.1).le
    exact ⟨(inverse_shift_order h1 (by have hst : normShift t ≤ 3/2 := hs.2; linarith)).trans_eq hinv,
      hinv.symm.le.trans (inverse_shift_order h2 (by linarith))⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    refine ⟨1,zero_lt_one,fun _ => 0,by simp,by simp⟩

end Favard
