import Favard.CertifiedThirdRegion
import Favard.DualRows215Packed
import Favard.DualRows216Packed
import Favard.DualRows217Packed
import Favard.DualRows218Packed
import Favard.DualRows219Packed
import Favard.DualRows220Packed
import Favard.DualRows221Packed
import Favard.DualRows222Packed
import Favard.DualRows223Packed

/-! Continuation across the next two dual intervals and the continuous rows between them. -/
noncomputable section
open MeasureTheory Set
namespace Favard

private theorem exterior_of_dual_rows {ι : Type*} [Fintype ι] (r : ι → DualRows.Template)
    (hr : ∀ i, DualRows.Checked (r i)) {a b : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hcover : ∀ z ∈ Icc (a/(1+a)) (b/(1+b)),
      ∃ i, (r i).R*(3*z) ∈ Icc ((r i).A : ℝ) ((r i).B : ℝ)) : exteriorRateBound a b := by
  apply exterior_rate_of_spatial_inverse ha hab hb
  intro ε hε
  obtain ⟨H,hH,hm⟩ := DualRows.family r hr _ hcover hε.1 hε.2
  refine ⟨H,hH,?_⟩
  intro z hz n
  have hden : 0 < 1+b := by linarith
  have hz₁ : z < 1 := hz.2.trans_lt ((div_lt_iff₀ hden).mpr (by linarith))
  have hfun : (fun x => relativeProfile n z x) = frozenTail n z :=
    DualSpatial.transferProfile_eq_frozenTail n hz₁
  simpa only [hfun] using (hm z hz n).2

open DualRows in
theorem certified_rate_fourth_dual_interval : exteriorRateBound (917/1243) (1837/2483) := by
  let r : Fin 3 → Template := ![row215Packed,row216Packed,row217Packed]
  have hr : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact row215Packed_checked
    · exact row216Packed_checked
    · exact row217Packed_checked
  apply exterior_of_dual_rows r hr (by norm_num) (by norm_num) (by norm_num)
  intro z hz
  have hz' : z ∈ Icc (1834/4320 : ℝ) (1837/4320) := by norm_num at hz ⊢; exact hz
  by_cases h₁ : z ≤ (1835/4320 : ℝ)
  · refine ⟨0,?_⟩
    change (1834 : ℝ) ≤ 1440*(3*z) ∧ 1440*(3*z) ≤ 1835
    constructor <;> linarith [hz'.1]
  · by_cases h₂ : z ≤ (1836/4320 : ℝ)
    · refine ⟨1,?_⟩
      change (1835 : ℝ) ≤ 1440*(3*z) ∧ 1440*(3*z) ≤ 1836
      constructor <;> linarith
    · refine ⟨2,?_⟩
      change (1836 : ℝ) ≤ 1440*(3*z) ∧ 1440*(3*z) ≤ 1837
      constructor <;> linarith [hz'.2]

private def middleRows := (Cover.firstRows.drop 44).take 2

private theorem middle_chain : Cover.chain ⟨1837,1440⟩ ⟨613,480⟩ middleRows = true := by decide +kernel

private def isContinuous : Cover.Row → Bool
  | .continuous .. => true
  | _ => false

private theorem middle_continuous : middleRows.all isContinuous = true := by decide +kernel

theorem rate_between_dual_intervals : exteriorRateBound (1837/2483) (613/827) := by
  apply exterior_rate_of_growth (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ)<1/50)
  intro m l t ht
  have ht' : t ∈ Icc (1837/2483 : ℝ) (613/827) := ht
  have hden : 0 < 1+t := by linarith [ht'.1]
  have h₁ : (1837/1440 : ℝ) ≤ normShift t := (le_div_iff₀ hden).mpr (by linarith [ht'.1])
  have h₂ : normShift t ≤ (613/480 : ℝ) := (div_le_iff₀ hden).mpr (by linarith [ht'.2])
  obtain ⟨r,hr,hrOn⟩ := Cover.chain_sound middle_chain
    (by simpa [Cover.Pt.val] using h₁) (by simpa [Cover.Pt.val] using h₂)
  have hmem : r ∈ Cover.Band.first.rows := List.mem_of_mem_drop (List.mem_of_mem_take hr)
  have htag := List.all_eq_true.mp middle_continuous r hr
  cases r with
  | continuous i n lo hi =>
    exact cover_first_continuous_growth hmem t (by linarith [ht'.1]) (by linarith [ht'.2]) hrOn m l
  | dual => simp [isContinuous] at htag
  | refined => simp [isContinuous] at htag
  | flat => simp [isContinuous] at htag

open DualRows in
theorem certified_rate_fifth_dual_interval : exteriorRateBound (613/827) (41/55) := by
  let r : Fin 6 → Template := ![row218Packed,row219Packed,row220Packed,row221Packed,row222Packed,row223Packed]
  have hr : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact row218Packed_checked
    · exact row219Packed_checked
    · exact row220Packed_checked
    · exact row221Packed_checked
    · exact row222Packed_checked
    · exact row223Packed_checked
  apply exterior_of_dual_rows r hr (by norm_num) (by norm_num) (by norm_num)
  intro z hz
  have hz' : z ∈ Icc (1839/4320 : ℝ) (1845/4320) := by norm_num at hz ⊢; exact hz
  by_cases h₁ : z ≤ (1840/4320 : ℝ)
  · refine ⟨0,?_⟩
    change (1839 : ℝ) ≤ 1440*(3*z) ∧ 1440*(3*z) ≤ 1840
    constructor <;> linarith [hz'.1]
  by_cases h₂ : z ≤ (1841/4320 : ℝ)
  · refine ⟨1,?_⟩
    change (1840 : ℝ) ≤ 1440*(3*z) ∧ 1440*(3*z) ≤ 1841
    constructor <;> linarith
  by_cases h₃ : z ≤ (1842/4320 : ℝ)
  · refine ⟨2,?_⟩
    change (1841 : ℝ) ≤ 1440*(3*z) ∧ 1440*(3*z) ≤ 1842
    constructor <;> linarith
  by_cases h₄ : z ≤ (1843/4320 : ℝ)
  · refine ⟨3,?_⟩
    change (1842 : ℝ) ≤ 1440*(3*z) ∧ 1440*(3*z) ≤ 1843
    constructor <;> linarith
  by_cases h₅ : z ≤ (1844/4320 : ℝ)
  · refine ⟨4,?_⟩
    change (1843 : ℝ) ≤ 1440*(3*z) ∧ 1440*(3*z) ≤ 1844
    constructor <;> linarith
  · refine ⟨5,?_⟩
    change (1844 : ℝ) ≤ 1440*(3*z) ∧ 1440*(3*z) ≤ 1845
    constructor <;> linarith [hz'.2]

theorem extendedRegion_two_sided :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      c * Real.log n ≤ (n : ℝ) * (∫ t in (1/2 : ℝ)..(41/55), slopeLength n t) ∧
      (n : ℝ) * (∫ t in (1/2 : ℝ)..(41/55), slopeLength n t) ≤ C * Real.log n := by
  obtain ⟨c,C,hc,hC,hthird⟩ := thirdRegion_two_sided
  have hupper : exteriorIntervalOrder (1/2) (917/1243) := ⟨C,hC,fun n hn => (hthird n hn).2⟩
  have hfourth := exteriorIntervalOrder_of_rate (by norm_num) (by norm_num) (by norm_num)
    certified_rate_fourth_dual_interval
  have hmiddle := exteriorIntervalOrder_of_rate (by norm_num) (by norm_num) (by norm_num)
    rate_between_dual_intervals
  have hfifth := exteriorIntervalOrder_of_rate (by norm_num) (by norm_num) (by norm_num)
    certified_rate_fifth_dual_interval
  obtain ⟨B,hB,hfinal⟩ := exteriorIntervalOrder_append hupper
    (exteriorIntervalOrder_append hfourth (exteriorIntervalOrder_append hmiddle hfifth))
  refine ⟨c,B,hc,hB,fun n hn => ⟨?_,hfinal n hn⟩⟩
  have hmono := intervalIntegral.integral_mono_interval (μ:=volume)
    (le_refl (1/2 : ℝ)) (by norm_num : (1/2 : ℝ) ≤ 917/1243)
    (by norm_num : (917/1243 : ℝ) ≤ 41/55)
    (Filter.Eventually.of_forall (fun t => (slopeLength_pos n t).le))
    ((continuous_slopeLength n).intervalIntegrable _ _)
  exact (hthird n hn).1.trans (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg n))

end Favard
