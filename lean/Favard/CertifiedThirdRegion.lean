import Favard.CertifiedSecondRegion
import Favard.DualRowsThirdGap

/-! Two-sided projection length order through the third dual interval and its continuous continuation. -/
noncomputable section
open MeasureTheory Set
namespace Favard

theorem certified_rate_third_dual_interval : exteriorRateBound (457/623) (1831/2489) := by
  apply exterior_rate_of_spatial_inverse (by norm_num) (by norm_num) (by norm_num)
  intro ε hε
  obtain ⟨H,hH,hm⟩ := DualRows.inverseSquareThirdGap hε.1 hε.2
  refine ⟨H,hH,?_⟩
  intro z hz n
  have hz' : z ∈ Icc (1828/4320 : ℝ) (1831/4320) := by
    norm_num at hz ⊢
    exact hz
  have hz₁ : z < 1 := by linarith [hz'.2]
  have hfun : (fun x => relativeProfile n z x) = frozenTail n z :=
    DualSpatial.transferProfile_eq_frozenTail n hz₁
  simpa only [hfun] using (hm z hz' n).2

private def tailRows := (Cover.firstRows.drop 38).take 3

private theorem tail_chain : Cover.chain ⟨1831,1440⟩ ⟨917,720⟩ tailRows = true := by decide +kernel

private def isContinuous : Cover.Row → Bool
  | .continuous .. => true
  | _ => false

private theorem tail_continuous : tailRows.all isContinuous = true := by decide +kernel

private theorem tail_row_rate (r : Cover.Row) (hr : r ∈ tailRows) :
    patchRateBound (rowSlopeSet (1831/2489) .first r) := by
  have hmem : r ∈ Cover.Band.first.rows := List.mem_of_mem_drop (List.mem_of_mem_take hr)
  have htag := List.all_eq_true.mp tail_continuous r hr
  cases r with
  | continuous i n lo hi =>
    apply patchRateBound_of_row_intervals (by norm_num)
    intro a d ha had hd hrow
    exact exterior_rate_of_growth ha had hd (by norm_num : (0:ℝ)<1/50) (fun m l t ht =>
      cover_first_continuous_growth hmem t (ha.trans_le ht.1).le (ht.2.trans hd) (hrow t ht) m l)
  | dual => simp [isContinuous] at htag
  | refined => simp [isContinuous] at htag
  | flat => simp [isContinuous] at htag

theorem rate_thirdRegion_tail : exteriorRateBound (1831/2489) (917/1243) := by
  let R := fun j : Fin tailRows.length => rowSlopeSet (1831/2489) .first (tailRows.get j)
  apply patchRateBound_of_finite_cover measurableSet_Ioc R (fun _ => measurableSet_rowSlopeSet ..)
  · intro t ht
    have ht' : t ∈ Ioc (1831/2489 : ℝ) (917/1243) := ht
    have hden : 0 < 1+t := by linarith [ht'.1]
    have hlo : (1831/1440 : ℝ) ≤ 3*t/(1+t) := (le_div_iff₀ hden).mpr (by linarith [ht'.1])
    have hhi : 3*t/(1+t) ≤ (917/720 : ℝ) := (div_le_iff₀ hden).mpr (by linarith [ht'.2])
    obtain ⟨r,hr,hrOn⟩ := Cover.chain_sound tail_chain
      (by simpa [Cover.Pt.val] using hlo) (by simpa [Cover.Pt.val] using hhi)
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hr
    refine ⟨j,⟨ht'.1,by linarith [ht'.2]⟩,?_,?_⟩
    · change _ ≤ _ ∧ _ ≤ _
      norm_num [Cover.Band.assigned,Cover.Band.bounds,Cover.Pt.val]
      exact ⟨by linarith only [hlo],by linarith only [hhi]⟩
    · change (tailRows.get j).On _
      rwa [hj]
  · exact fun j => tail_row_rate _ (List.get_mem ..)

theorem thirdRegion_two_sided :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      c * Real.log n ≤ (n : ℝ) * (∫ t in (1/2 : ℝ)..(917/1243), slopeLength n t) ∧
      (n : ℝ) * (∫ t in (1/2 : ℝ)..(917/1243), slopeLength n t) ≤ C * Real.log n := by
  obtain ⟨c,C,hc,hC,hsecond⟩ := secondRegion_two_sided
  have hupper : exteriorIntervalOrder (1/2) (457/623) := ⟨C,hC,fun n hn => (hsecond n hn).2⟩
  have hgapOrder := exteriorIntervalOrder_of_rate (by norm_num) (by norm_num) (by norm_num)
    certified_rate_third_dual_interval
  have htailOrder := exteriorIntervalOrder_of_rate (by norm_num) (by norm_num) (by norm_num)
    rate_thirdRegion_tail
  obtain ⟨B,hB,hfinal⟩ := exteriorIntervalOrder_append (exteriorIntervalOrder_append hupper hgapOrder) htailOrder
  refine ⟨c,B,hc,hB,fun n hn => ⟨?_,hfinal n hn⟩⟩
  have hmono := intervalIntegral.integral_mono_interval (μ:=volume)
    (le_refl (1/2 : ℝ)) (by norm_num : (1/2 : ℝ) ≤ 457/623)
    (by norm_num : (457/623 : ℝ) ≤ 917/1243)
    (Filter.Eventually.of_forall (fun t => (slopeLength_pos n t).le))
    ((continuous_slopeLength n).intervalIntegrable _ _)
  exact (hsecond n hn).1.trans (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg n))

end Favard
