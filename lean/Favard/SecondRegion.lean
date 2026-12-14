import Favard.FirstRegion

/-! Extension of the first connected slope interval through the next pair of dual rows. -/
noncomputable section
open MeasureTheory Set
namespace Favard

private def nextContinuousRows := (Cover.firstRows.drop 31).take 4

private theorem next_chain :
    Cover.chain ⟨91,72⟩ ⟨457,360⟩ nextContinuousRows = true := by decide +kernel

private def isContinuous : Cover.Row → Bool
  | .continuous .. => true
  | _ => false

private theorem next_continuous : nextContinuousRows.all isContinuous = true := by decide +kernel

private theorem next_row_rate (h : bandContinuousRowGrowth .first) (r : Cover.Row)
    (hr : r ∈ nextContinuousRows) : patchRateBound (rowSlopeSet (91/125) .first r) := by
  have hmem : r ∈ Cover.Band.first.rows := List.mem_of_mem_drop (List.mem_of_mem_take hr)
  have htag := List.all_eq_true.mp next_continuous r hr
  cases r with
  | continuous i n lo hi =>
    apply patchRateBound_of_row_intervals (by norm_num)
    intro a d ha had hd hrow
    exact exterior_rate_of_growth ha had hd (by norm_num : (0:ℝ)<1/50) (fun m l t ht =>
      h hmem t (ha.trans_le ht.1).le (ht.2.trans hd) (hrow t ht) m l)
  | dual => simp [isContinuous] at htag
  | refined => simp [isContinuous] at htag
  | flat => simp [isContinuous] at htag

/-- Four continuous rows extend the covered slopes immediately after the second dual interval. -/
theorem rate_secondRegion_tail (h : bandContinuousRowGrowth .first) :
    exteriorRateBound (91/125) (457/623) := by
  let R := fun j : Fin nextContinuousRows.length => rowSlopeSet (91/125) .first (nextContinuousRows.get j)
  apply patchRateBound_of_finite_cover measurableSet_Ioc R (fun _ => measurableSet_rowSlopeSet ..)
  · intro t ht
    have ht' : t ∈ Ioc (91/125 : ℝ) (457/623) := ht
    have hden : 0 < 1+t := by linarith [ht'.1]
    have hlo : (91/72 : ℝ) ≤ 3*t/(1+t) := (le_div_iff₀ hden).mpr (by linarith [ht'.1])
    have hhi : 3*t/(1+t) ≤ (457/360 : ℝ) := (div_le_iff₀ hden).mpr (by linarith [ht'.2])
    obtain ⟨r,hr,hrOn⟩ := Cover.chain_sound next_chain
      (by simpa [Cover.Pt.val] using hlo) (by simpa [Cover.Pt.val] using hhi)
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hr
    refine ⟨j,⟨ht'.1,by linarith [ht'.2]⟩,?_,?_⟩
    · change _ ≤ _ ∧ _ ≤ _
      norm_num [Cover.Band.assigned,Cover.Band.bounds,Cover.Pt.val]
      exact ⟨by linarith only [hlo],by linarith only [hhi]⟩
    · change (nextContinuousRows.get j).On _
      rwa [hj]
  · exact fun j => next_row_rate h _ (List.get_mem ..)

theorem secondRegion_two_sided_of_first_continuous (h : bandContinuousRowGrowth .first)
    (hgap : exteriorRateBound (101/139) (91/125)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      c * Real.log n ≤ (n : ℝ) * (∫ t in (1/2 : ℝ)..(457/623), slopeLength n t) ∧
      (n : ℝ) * (∫ t in (1/2 : ℝ)..(457/623), slopeLength n t) ≤ C * Real.log n := by
  obtain ⟨c,C,hc,hC,hfirst⟩ := firstRegion_two_sided_of_first_continuous h
  have hupper : exteriorIntervalOrder (1/2) (101/139) := ⟨C,hC,fun n hn => (hfirst n hn).2⟩
  have hgapOrder := exteriorIntervalOrder_of_rate (by norm_num) (by norm_num) (by norm_num) hgap
  have htailOrder := exteriorIntervalOrder_of_rate (by norm_num) (by norm_num) (by norm_num)
    (rate_secondRegion_tail h)
  obtain ⟨B,hB,hfinal⟩ := exteriorIntervalOrder_append (exteriorIntervalOrder_append hupper hgapOrder) htailOrder
  refine ⟨c,B,hc,hB,fun n hn => ⟨?_,hfinal n hn⟩⟩
  have hmono := intervalIntegral.integral_mono_interval (μ:=volume)
    (le_refl (1/2 : ℝ)) (by norm_num : (1/2 : ℝ) ≤ 101/139)
    (by norm_num : (101/139 : ℝ) ≤ 457/623)
    (Filter.Eventually.of_forall (fun t => (slopeLength_pos n t).le))
    ((continuous_slopeLength n).intervalIntegrable _ _)
  exact (hfirst n hn).1.trans (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg n))

end Favard
