import Favard.BalancedEndpointInverseSound

/-! Finite fifth inverse moment certificates for the original pre-delay spatial profile. -/
noncomputable section
open MeasureTheory Set
namespace Favard.BalancedEndpointInverse

theorem familyAt {num den : ℕ} (hden : 0 < den) {ι : Type*} [Fintype ι] (r : ι → Template) (h : ∀ i, Checked (r i) num den)
    (S : Set ℝ) (hs : ∀ z ∈ S, ∃ i, (r i).R*(3*z) ∈ Icc ((r i).A:ℝ) ((r i).B:ℝ))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ S, ∀ b : ℕ,
      IntegrableOn (fun x => (frozenTail b z x)⁻¹^5) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail b z x)⁻¹^5) ≤ C * ((num:ℝ)/den)^b := by
  apply DualSpatial.family_bound 5 S ((num:ℝ)/den) (by positivity) (fun i => weight (r i))
    (fun i => profile (r i)) (fun i => (h i).weight_ok) (fun i => (h i).comparable) _ hε hε'
  · exact fun i => ⟨1,by norm_num,fun x _ => ((h i).weight_bounds x).1⟩
  · intro z hz
    obtain ⟨i,hU⟩ := hs z hz
    have hR : 0 < ((r i).R:ℝ) := by exact_mod_cast (h i).size.1
    have hA : ((r i).R:ℝ) ≤ (r i).A := by exact_mod_cast (h i).range.1
    have hB : 2*((r i).B:ℝ) ≤ 3*((r i).R:ℝ) := by exact_mod_cast (h i).range.2.2
    refine ⟨?_,?_,i,(h i).rowAt hden hU⟩
    · by_contra! hc; nlinarith only [hA,hU.1,mul_pos hR (sub_pos.mpr hc)]
    · by_contra! hc; nlinarith only [hB,hU.2,mul_pos hR (sub_pos.mpr hc)]

theorem family {ι : Type*} [Fintype ι] (r : ι → Template) (h : ∀ i, Checked (r i))
    (S : Set ℝ) (hs : ∀ z ∈ S, ∃ i, (r i).R*(3*z) ∈ Icc ((r i).A:ℝ) ((r i).B:ℝ))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ S, ∀ b : ℕ,
      IntegrableOn (fun x => (frozenTail b z x)⁻¹^5) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail b z x)⁻¹^5) ≤ C * (23/10:ℝ)^b :=
  familyAt (by decide) r h S hs hε hε'

end Favard.BalancedEndpointInverse
