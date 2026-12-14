import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Interval.Set.Union
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Nested equal-width half-open intervals in the delayed angular coordinate. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

def laggedMeshWidth (c : ℝ) (m : ℕ) : ℝ := c/(4:ℝ)^m

def laggedMeshBin (a c : ℝ) (m i : ℕ) : Set ℝ :=
  Set.Ioc (a+(i:ℝ)*laggedMeshWidth c m) (a+((i:ℝ)+1)*laggedMeshWidth c m)

theorem laggedMeshWidth_pos {c : ℝ} (hc : 0 < c) (m : ℕ) : 0 < laggedMeshWidth c m := by
  unfold laggedMeshWidth; positivity

theorem laggedMeshBin_volume {a c : ℝ} (hc : 0 < c) (m i : ℕ) :
    volume.real (laggedMeshBin a c m i) = laggedMeshWidth c m := by
  rw [laggedMeshBin, measureReal_def, Real.volume_Ioc,
    show a+((i:ℝ)+1)*laggedMeshWidth c m-(a+(i:ℝ)*laggedMeshWidth c m) = laggedMeshWidth c m by ring]
  exact ENNReal.toReal_ofReal (laggedMeshWidth_pos hc m).le

theorem laggedMeshBin_diameter {a c : ℝ} (_hc : 0 < c) (m i : ℕ) :
    ∀ x ∈ laggedMeshBin a c m i, ∀ y ∈ laggedMeshBin a c m i, |x-y| ≤ laggedMeshWidth c m := by
  intro x hx y hy
  change _ ∈ Set.Ioc _ _ at hx hy
  exact abs_le.mpr ⟨by linarith only [hx.1,hy.2], by linarith only [hx.2,hy.1]⟩

theorem laggedMeshBin_disjoint {a c : ℝ} (hc : 0 < c) (m : ℕ) :
    Pairwise (fun i j : ℕ => Disjoint (laggedMeshBin a c m i) (laggedMeshBin a c m j)) := by
  have hpos := laggedMeshWidth_pos hc m
  have hlt (i j : ℕ) (hij : i < j) : Disjoint (laggedMeshBin a c m i) (laggedMeshBin a c m j) := by
    apply Set.Ioc_disjoint_Ioc_of_le
    have hcast : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    nlinarith only [mul_le_mul_of_nonneg_right hcast hpos.le]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt _ _ h
  · exact (hlt _ _ h).symm

theorem laggedMeshWidth_mul_pow (c : ℝ) (m v : ℕ) : (4:ℝ)^v * laggedMeshWidth c (m+v) = laggedMeshWidth c m := by
  unfold laggedMeshWidth
  rw [pow_add]
  field_simp

theorem laggedMeshBin_child (a c : ℝ) (m v i j : ℕ) :
    laggedMeshBin a c (m+v) (i*4^v+j) = laggedMeshBin (a+(i:ℝ)*laggedMeshWidth c m) c (m+v) j := by
  unfold laggedMeshBin
  have h := laggedMeshWidth_mul_pow c m v
  push_cast
  have hleft : a+((i:ℝ)*(4:ℝ)^v+(j:ℝ))*laggedMeshWidth c (m+v) =
      a+(i:ℝ)*laggedMeshWidth c m+(j:ℝ)*laggedMeshWidth c (m+v) := by
    rw [add_mul, mul_assoc, h, ← add_assoc]
  have hright : a+((i:ℝ)*(4:ℝ)^v+(j:ℝ)+1)*laggedMeshWidth c (m+v) =
      a+(i:ℝ)*laggedMeshWidth c m+((j:ℝ)+1)*laggedMeshWidth c (m+v) := by
    nlinarith only [hleft]
  rw [hleft, hright]

theorem laggedMeshBin_children {a c : ℝ} (hc : 0 < c) (m v i : ℕ) :
    (⋃ j : Fin (4^v), laggedMeshBin a c (m+v) (i*4^v+j)) = laggedMeshBin a c m i := by
  simp_rw [laggedMeshBin_child]
  let x := a+(i:ℝ)*laggedMeshWidth c m
  let z (j : ℕ) := x+(j:ℝ)*laggedMeshWidth c (m+v)
  have he : Set.Ioc (z 0) (z (4^v)) = laggedMeshBin a c m i := by
    unfold z x laggedMeshBin
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_pow, Nat.cast_ofNat, laggedMeshWidth_mul_pow]
    congr 1
    ring
  have hz : Monotone z := fun n m hnm => by
    have hcast : (n:ℝ) ≤ m := by exact_mod_cast hnm
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcast (laggedMeshWidth_pos hc _).le)
  rw [← he]
  apply subset_antisymm
  · apply iUnion_subset
    intro j
    apply Set.Ioc_subset_Ioc (hz (Nat.zero_le _))
    simpa only [z, Nat.cast_succ, x] using hz j.isLt
  · have h := Ioc_subset_biUnion_Ioc (4^v) z
    intro u hu
    obtain ⟨j,hj,huj⟩ := mem_iUnion₂.mp (h hu)
    refine mem_iUnion.mpr ⟨⟨j,mem_range.mp hj⟩,?_⟩
    simpa only [z, x, laggedMeshBin, Nat.cast_add, Nat.cast_one] using huj

theorem laggedMeshBin_child_subset {a c : ℝ} (hc : 0 < c) (m v i : ℕ) (j : Fin (4^v)) :
    laggedMeshBin a c (m+v) (i*4^v+j) ⊆ laggedMeshBin a c m i := by
  rw [← laggedMeshBin_children hc m v i]
  exact subset_iUnion (fun k : Fin (4^v) => laggedMeshBin a c (m+v) (i*4^v+k)) j

end Favard
