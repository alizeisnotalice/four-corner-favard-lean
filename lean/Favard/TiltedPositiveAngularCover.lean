import Favard.TiltedPositiveAngularMarkov

/-! Refining a covering layer to the depth of a later prefix. -/

noncomputable section
open MeasureTheory Set
namespace Favard.TiltedPositiveAngular

theorem meshBin_rebase (a c : ℝ) (n k : ℕ) :
    meshBin (a+(k:ℝ)*meshWidth c n) c n 0 = meshBin a c n k := by
  unfold meshBin
  simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul]
  congr 1
  ring

/-- Refine each member of a disjoint cover to depth (m+v), preserving
the covered set and the width constant of every bin. -/
theorem meshCover_refine {ι : Type*} (a c : ι → ℝ) (m v : ℕ)
    (hc : ∀ i, 0 < c i)
    (hd : Pairwise (fun i j => Disjoint (meshBin (a i) (c i) m 0) (meshBin (a j) (c j) m 0))) :
    ∃ A : ι × Fin (4^v) → ℝ,
      (∀ p, meshBin (A p) (c p.1) (m+v) 0 ⊆ meshBin (a p.1) (c p.1) m 0) ∧
      (Pairwise (fun p q => Disjoint (meshBin (A p) (c p.1) (m+v) 0)
        (meshBin (A q) (c q.1) (m+v) 0))) ∧
      (⋃ p, meshBin (A p) (c p.1) (m+v) 0) = ⋃ i, meshBin (a i) (c i) m 0 := by
  let A (p : ι × Fin (4^v)) := a p.1 + (p.2.val:ℝ)*meshWidth (c p.1) (m+v)
  have he (p : ι × Fin (4^v)) :=
    meshBin_rebase (a p.1) (c p.1) (m+v) p.2.val
  have hs (p : ι × Fin (4^v)) :
      meshBin (A p) (c p.1) (m+v) 0 ⊆ meshBin (a p.1) (c p.1) m 0 := by
    change meshBin (a p.1 + (p.2.val:ℝ)*meshWidth (c p.1) (m+v)) (c p.1) (m+v) 0 ⊆ _
    rw [he]
    simpa only [zero_mul,zero_add] using
      meshBin_child_subset (a := a p.1) (hc p.1) m v 0 p.2
  refine ⟨A, hs, ?_, ?_⟩
  · rintro ⟨i,j⟩ ⟨i',j'⟩ hne
    by_cases hi : i = i'
    · subst i'
      change Disjoint (meshBin (A (i,j)) (c i) (m+v) 0) (meshBin (A (i,j')) (c i) (m+v) 0)
      dsimp only [A]
      rw [meshBin_rebase, meshBin_rebase]
      apply meshBin_disjoint (hc i) (m+v)
      intro hj
      exact hne (congrArg (Prod.mk i) (Fin.ext hj))
    · exact (hd hi).mono (hs _) (hs _)
  · simp only [A, iUnion_prod', meshBin_rebase]
    congr 1
    funext i
    simpa only [zero_mul,zero_add] using meshBin_children (a := a i) (hc i) m v 0

end Favard.TiltedPositiveAngular

#print axioms Favard.TiltedPositiveAngular.meshCover_refine
