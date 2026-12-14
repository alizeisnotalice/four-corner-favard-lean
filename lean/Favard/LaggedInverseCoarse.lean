import Favard.LaggedInverseVerified
import Favard.LaggedInverse2303
import Favard.LaggedInverse2304

/-! Two fifth inverse moment certificates for the first delayed-coordinate gap. -/
noncomputable section
open Set MeasureTheory
namespace Favard.LaggedInverse

theorem inverseFifthCoarse {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Icc (2303/5376:ℝ) (2305/5376), ∀ b : ℕ,
      IntegrableOn (fun x => (frozenTail b z x)⁻¹^5) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail b z x)⁻¹^5) ≤ C * (23/10:ℝ)^b := by
  let r : Bool → Template := fun b => if b then cell2304 else cell2303
  have hr (d : Bool) : Checked (r d) := by
    cases d
    · exact cell2303_checked
    · exact cell2304_checked
  apply family r hr _ _ hε hε'
  intro z hz
  rcases le_total z (3/7) with h|h
  · refine ⟨false, ?_⟩
    change 2303 ≤ (1792:ℝ)*(3*z) ∧ (1792:ℝ)*(3*z) ≤ 2304
    constructor <;> linarith [hz.1]
  · refine ⟨true, ?_⟩
    change 2304 ≤ (1792:ℝ)*(3*z) ∧ (1792:ℝ)*(3*z) ≤ 2305
    constructor <;> linarith [hz.2]

theorem inverseFifthCoarse_slope {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (2303/3073:ℝ) (2305/3071), ∀ b : ℕ,
      IntegrableOn (fun x => (frozenTail b (t/(1+t)) x)⁻¹^5) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail b (t/(1+t)) x)⁻¹^5) ≤ C * (23/10:ℝ)^b := by
  obtain ⟨C,hC,h⟩ := inverseFifthCoarse hε hε'
  refine ⟨C,hC,fun t ht => h _ ?_⟩
  have hp : 0 < 1+t := by linarith [ht.1]
  exact ⟨(le_div_iff₀ hp).mpr (by linarith [ht.1]), (div_le_iff₀ hp).mpr (by linarith [ht.2])⟩

/-- The original first-gap interval is contained in the two checked coarse cells. -/
theorem inverseFifthFirstGap {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (14809/19751:ℝ) (118511/157969), ∀ b : ℕ,
      IntegrableOn (fun x => (frozenTail b (t/(1+t)) x)⁻¹^5) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail b (t/(1+t)) x)⁻¹^5) ≤ C * (23/10:ℝ)^b := by
  obtain ⟨C,hC,h⟩ := inverseFifthCoarse_slope hε hε'
  exact ⟨C,hC,fun t ht => h t ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩

theorem inverseFifthEnlarged {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Icc (59236/138240:ℝ) (59256/138240), ∀ b : ℕ,
      IntegrableOn (fun x => (frozenTail b z x)⁻¹^5) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail b z x)⁻¹^5) ≤ C * (23/10:ℝ)^b := by
  obtain ⟨C,hC,h⟩ := inverseFifthCoarse hε hε'
  exact ⟨C,hC,fun z hz => h z ⟨by linarith [hz.1],by linarith [hz.2]⟩⟩

end Favard.LaggedInverse
