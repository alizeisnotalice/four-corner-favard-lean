import Favard.DualRowsVerified

noncomputable section
open MeasureTheory Set
namespace Favard.DualRows

theorem normalizedCover {ι : Type*} [Fintype ι] (r : ι → Template)
    (hc : ∀ i, Checked (r i)) (lo hi : ℝ)
    (cover : ∀ u ∈ Icc lo hi, ∃ i, (r i).A ≤ (r i).R*u ∧ (r i).R*u ≤ (r i).B)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Icc (lo/3) (hi/3), ∀ b : ℕ,
      IntegrableOn (fun x => (frozenTail b z x)⁻¹^2) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail b z x)⁻¹^2) ≤ C * (2309/2000:ℝ)^b := by
  apply family r hc _ _ hε hε'
  intro z hz
  have hu : 3*z ∈ Icc lo hi := by constructor <;> linarith [hz.1, hz.2]
  obtain ⟨i, hA, hB⟩ := cover (3*z) hu
  refine ⟨i, ?_⟩
  change (r i).R * (3*z) ∈ Icc ((r i).A:ℝ) ((r i).B:ℝ)
  constructor <;> norm_cast at * <;> assumption

end Favard.DualRows
