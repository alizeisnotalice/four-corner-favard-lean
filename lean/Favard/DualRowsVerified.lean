import Favard.DualRowsSound
import Favard.DualRows208

/-! Explicit inverse-square moment for the first second-moment row of the archive. -/
noncomputable section
open MeasureTheory Set
namespace Favard.DualRows

theorem family {ι : Type*} [Fintype ι] (r : ι → Template) (h : ∀ i, Checked (r i))
    (S : Set ℝ) (hs : ∀ z ∈ S, ∃ i, (r i).R*(3*z) ∈ Icc ((r i).A:ℝ) ((r i).B:ℝ))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ S, ∀ b : ℕ,
      IntegrableOn (fun x => (frozenTail b z x)⁻¹^2) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail b z x)⁻¹^2) ≤ C * (2309/2000:ℝ)^b := by
  apply DualSpatial.family_bound 2 S (2309/2000) (by norm_num) (fun i => weight (r i))
    (fun i => profile (r i)) (fun i => (h i).weight_ok) (fun i => (h i).comparable) _ hε hε'
  · exact fun i => ⟨1,by norm_num,fun x _ => ((h i).weight_bounds x).1⟩
  · intro z hz
    obtain ⟨i,hU⟩ := hs z hz
    have hR : 0 < ((r i).R:ℝ) := by exact_mod_cast (h i).size.1
    have hA : ((r i).R:ℝ) ≤ (r i).A := by exact_mod_cast (h i).range.1
    have hB : 2*((r i).B:ℝ) ≤ 3*((r i).R:ℝ) := by exact_mod_cast (h i).range.2.2
    refine ⟨?_,?_,i,(h i).row hU⟩
    · by_contra! hc; nlinarith only [hA,hU.1,mul_pos hR (sub_pos.mpr hc)]
    · by_contra! hc; nlinarith only [hB,hU.2,mul_pos hR (sub_pos.mpr hc)]

/-- Original row 208 has parameter interval 1727/1440 ≤ u ≤ 1728/1440,
where u = 3z. With this witness the bound requires no row hypotheses. -/
theorem inverseSquare208 {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Icc (1727/4320:ℝ) (2/5), ∀ b : ℕ,
      IntegrableOn (fun x => (frozenTail b z x)⁻¹^2) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail b z x)⁻¹^2) ≤ C * (2309/2000:ℝ)^b := by
  apply family (ι := Unit) (fun _ => row208) (fun _ => row208_checked) _ _ hε hε'
  intro z hz; refine ⟨(), ?_⟩
  change 1727 ≤ (1440:ℝ)*(3*z) ∧ (1440:ℝ)*(3*z) ≤ 1728
  constructor <;> linarith [hz.1,hz.2]

end Favard.DualRows
