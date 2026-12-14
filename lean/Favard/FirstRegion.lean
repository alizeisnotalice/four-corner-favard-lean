import Favard.RowIntervals
import Favard.CertifiedInterior
import Favard.TilingLower

/-! Quantitative order on the connected part proved by the spline rows and the two dual rows. -/
noncomputable section
open MeasureTheory Set
namespace Favard

def bandContinuousRowGrowth (b : Cover.Band) : Prop :=
  ∀ {i n lo hi : ℕ}, Cover.Row.continuous i n lo hi ∈ b.rows →
    ∀ t : ℝ, 1/2 ≤ t → t ≤ 1 → (Cover.Row.continuous i n lo hi).On (normShift t) →
      ∀ m l : ℕ, (1/50:ℝ)*(7/8:ℝ)^l * energyIncrement m t ≤ energyIncrement (m+l) t

def continuousRowGrowth : Prop := ∀ b : Cover.Band, bandContinuousRowGrowth b

private def initialRows := Cover.firstRows.take 29

private theorem initial_chain :
    Cover.chain ⟨1,1⟩ ⟨101,80⟩ initialRows = true := by decide +kernel

private def initialTag : Cover.Row → Bool
  | .continuous .. => true
  | .dual _ _ R lo hi => decide (R=1440 ∧ 1727 ≤ lo ∧ hi ≤ 1729)
  | _ => false

private theorem initialTag_ok : initialRows.all initialTag = true := by decide +kernel

private theorem rate_on_initial_row (h : bandContinuousRowGrowth .first) {c : ℝ} (hc : 1/2 < c)
    (r : Cover.Row) (hr : r ∈ initialRows) : patchRateBound (rowSlopeSet c .first r) := by
  have htag := List.all_eq_true.mp initialTag_ok r hr
  have hmem : r ∈ Cover.Band.first.rows := List.mem_of_mem_take hr
  cases r with
  | continuous i n u v =>
    apply patchRateBound_of_row_intervals hc
    intro a d ha had hd hrow
    exact exterior_rate_of_growth ha had hd (by norm_num : (0:ℝ)<1/50) (fun m l t ht =>
      h hmem t (ha.trans_le ht.1).le (ht.2.trans hd) (hrow t ht) m l)
  | dual i p R lo hi =>
    obtain ⟨hR,hlo,hhi⟩ := of_decide_eq_true htag
    subst R
    have hwide : patchRateBound (Icc (1727/2593:ℝ) (1729/2591)) := by
      have hw : patchRateBound (Ioc (1727/2593:ℝ) (1729/2591)) := certified_rate_around_two_thirds
      unfold patchRateBound at *
      simpa only [IntegrableOn, Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ:=volume)
        (a:=(1727/2593:ℝ)) (b:=(1729/2591:ℝ)))] using hw
    apply patchRateBound_mono _ hwide
    intro t ht
    have ht' : t ∈ Ioc c 1 := ht.1
    have hl : (lo:ℝ)/1440 ≤ 3*t/(1+t) := ht.2.2.1
    have hu : 3*t/(1+t) ≤ (hi:ℝ)/1440 := ht.2.2.2
    have hden : 0 < 1+t := by linarith [ht'.1]
    have h1 : (1727:ℝ)/1440 ≤ 3*t/(1+t) := (div_le_div_of_nonneg_right (by exact_mod_cast hlo) (by norm_num)).trans hl
    have h2 : 3*t/(1+t) ≤ (1729:ℝ)/1440 := hu.trans (div_le_div_of_nonneg_right (by exact_mod_cast hhi) (by norm_num))
    exact ⟨by linarith only [(le_div_iff₀ hden).mp h1],by linarith only [(div_le_iff₀ hden).mp h2]⟩
  | refined => simp [initialTag] at htag
  | flat => simp [initialTag] at htag

theorem rate_initialRegion_of_first_continuous (h : bandContinuousRowGrowth .first)
    {c : ℝ} (hc : 1/2 < c) :
    exteriorRateBound c (101/139) := by
  let R := fun j : Fin initialRows.length => rowSlopeSet c .first (initialRows.get j)
  apply patchRateBound_of_finite_cover measurableSet_Ioc R (fun _ => measurableSet_rowSlopeSet ..)
  · intro t ht
    have ht' : t ∈ Ioc c (101/139) := ht
    have hden : 0 < 1+t := by linarith [ht'.1]
    have hl : 1 ≤ 3*t/(1+t) := (le_div_iff₀ hden).mpr (by linarith [ht'.1])
    have hu : 3*t/(1+t) ≤ 101/80 := (div_le_iff₀ hden).mpr (by linarith [ht'.2])
    obtain ⟨r,hr,hru⟩ := Cover.chain_sound initial_chain
      (by simpa [Cover.Pt.val] using hl) (by simpa [Cover.Pt.val] using hu)
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hr
    refine ⟨j,⟨ht'.1,by linarith [ht'.2]⟩,?_,?_⟩
    · change _ ≤ _ ∧ _ ≤ _
      norm_num [Cover.Band.assigned,Cover.Band.bounds,Cover.Pt.val]
      exact ⟨hl,by linarith only [hu]⟩
    · change (initialRows.get j).On _
      rwa [hj]
  · exact fun j => rate_on_initial_row h hc _ (List.get_mem ..)

theorem rate_initialRegion_of_continuous (h : continuousRowGrowth) {c : ℝ} (hc : 1/2 < c) :
    exteriorRateBound c (101/139) :=
  rate_initialRegion_of_first_continuous (h .first) hc

theorem firstRegion_two_sided_of_first_continuous (h : bandContinuousRowGrowth .first) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ n : ℕ, 2 ≤ n →
      c*Real.log n ≤ (n:ℝ)*(∫ t in (1/2:ℝ)..(101/139),slopeLength n t) ∧
      (n:ℝ)*(∫ t in (1/2:ℝ)..(101/139),slopeLength n t) ≤ C*Real.log n := by
  obtain ⟨b,hb,hb',hu⟩ := tiling_interval_order
  have hl := tiling_interval_lower (b:=101/139-1/2) (by norm_num)
  rw [show (1/2:ℝ)+(101/139-1/2)=101/139 by ring] at hl
  obtain ⟨c,hc,hlo⟩ := hl
  have hfull : exteriorIntervalOrder (1/2) (101/139) := by
    by_cases he : 1/2+b ≤ 101/139
    · exact exteriorIntervalOrder_append hu (exteriorIntervalOrder_of_rate (by linarith) he
        (by norm_num) (rate_initialRegion_of_first_continuous h (by linarith)))
    · obtain ⟨C,hC,hU⟩ := hu
      refine ⟨C,hC,fun n hn => ?_⟩
      exact (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval (μ:=volume)
        (le_refl (1/2:ℝ)) (by norm_num : (1/2:ℝ) ≤ 101/139) (le_of_not_ge he)
        (Filter.Eventually.of_forall (fun t => (slopeLength_pos n t).le))
        ((continuous_slopeLength n).intervalIntegrable _ _)) (Nat.cast_nonneg n)).trans (hU n hn)
  obtain ⟨C,hC,hu⟩ := hfull
  exact ⟨c,C,hc,hC,fun n hn => ⟨hlo n hn,hu n hn⟩⟩

theorem firstRegion_two_sided_of_continuous (h : continuousRowGrowth) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ n : ℕ, 2 ≤ n →
      c*Real.log n ≤ (n:ℝ)*(∫ t in (1/2:ℝ)..(101/139),slopeLength n t) ∧
      (n:ℝ)*(∫ t in (1/2:ℝ)..(101/139),slopeLength n t) ≤ C*Real.log n :=
  firstRegion_two_sided_of_first_continuous (h .first)
end Favard
