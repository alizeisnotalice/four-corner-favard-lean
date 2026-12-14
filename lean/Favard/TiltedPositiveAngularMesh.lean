import Favard.TiltedPositiveAngularBlock
import Mathlib.Order.Interval.Set.Union

/-! Equal-volume angular bins and the exact regrouping after a frozen block. -/

noncomputable section
open MeasureTheory Set Finset
namespace Favard.TiltedPositiveAngular

def meshWidth (c : ℝ) (m : ℕ) : ℝ := c/(4:ℝ)^m

def meshBin (a c : ℝ) (m i : ℕ) : Set ℝ :=
  Set.Ioc (a+(i:ℝ)*meshWidth c m) (a+((i:ℝ)+1)*meshWidth c m)

theorem meshWidth_pos {c : ℝ} (hc : 0 < c) (m : ℕ) : 0 < meshWidth c m := by
  unfold meshWidth; positivity

theorem meshBin_volume {a c : ℝ} (hc : 0 < c) (m i : ℕ) :
    volume.real (meshBin a c m i) = meshWidth c m := by
  rw [meshBin, measureReal_def, Real.volume_Ioc,
    show a+((i:ℝ)+1)*meshWidth c m-(a+(i:ℝ)*meshWidth c m) = meshWidth c m by ring]
  exact ENNReal.toReal_ofReal (meshWidth_pos hc m).le

theorem meshBin_diameter {a c : ℝ} (_hc : 0 < c) (m i : ℕ) :
    diameterBound (meshBin a c m i) (meshWidth c m) := by
  intro x hx y hy
  change _ ∈ Set.Ioc _ _ at hx hy
  exact abs_le.mpr ⟨by linarith only [hx.1,hy.2], by linarith only [hx.2,hy.1]⟩

theorem meshBin_disjoint {a c : ℝ} (hc : 0 < c) (m : ℕ) :
    Pairwise (fun i j : ℕ => Disjoint (meshBin a c m i) (meshBin a c m j)) := by
  have hpos := meshWidth_pos hc m
  have hlt (i j : ℕ) (hij : i < j) : Disjoint (meshBin a c m i) (meshBin a c m j) := by
    apply Set.Ioc_disjoint_Ioc_of_le
    have hcast : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    nlinarith only [mul_le_mul_of_nonneg_right hcast hpos.le]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt _ _ h
  · exact (hlt _ _ h).symm

theorem meshWidth_mul_pow (c : ℝ) (m v : ℕ) : (4:ℝ)^v * meshWidth c (m+v) = meshWidth c m := by
  unfold meshWidth
  rw [pow_add]
  field_simp

theorem meshBin_child (a c : ℝ) (m v i j : ℕ) :
    meshBin a c (m+v) (i*4^v+j) = meshBin (a+(i:ℝ)*meshWidth c m) c (m+v) j := by
  unfold meshBin
  have h := meshWidth_mul_pow c m v
  push_cast
  have hleft : a+((i:ℝ)*(4:ℝ)^v+(j:ℝ))*meshWidth c (m+v) =
      a+(i:ℝ)*meshWidth c m+(j:ℝ)*meshWidth c (m+v) := by
    rw [add_mul, mul_assoc, h, ← add_assoc]
  have hright : a+((i:ℝ)*(4:ℝ)^v+(j:ℝ)+1)*meshWidth c (m+v) =
      a+(i:ℝ)*meshWidth c m+((j:ℝ)+1)*meshWidth c (m+v) := by
    nlinarith only [hleft]
  rw [hleft, hright]

theorem meshBin_children {a c : ℝ} (hc : 0 < c) (m v i : ℕ) :
    (⋃ j : Fin (4^v), meshBin a c (m+v) (i*4^v+j)) = meshBin a c m i := by
  simp_rw [meshBin_child]
  let x := a+(i:ℝ)*meshWidth c m
  let z (j : ℕ) := x+(j:ℝ)*meshWidth c (m+v)
  have he : Set.Ioc (z 0) (z (4^v)) = meshBin a c m i := by
    unfold z x meshBin
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_pow, Nat.cast_ofNat, meshWidth_mul_pow]
    congr 1
    ring
  have hz : Monotone z := fun n m hnm => by
    have hcast : (n:ℝ) ≤ m := by exact_mod_cast hnm
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcast (meshWidth_pos hc _).le)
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
    simpa only [z, x, meshBin, Nat.cast_add, Nat.cast_one] using huj

theorem meshBin_child_subset {a c : ℝ} (hc : 0 < c) (m v i : ℕ) (j : Fin (4^v)) :
    meshBin a c (m+v) (i*4^v+j) ⊆ meshBin a c m i := by
  rw [← meshBin_children hc m v i]
  exact subset_iUnion (fun k : Fin (4^v) => meshBin a c (m+v) (i*4^v+k)) j

def gridMoment (a c : ℝ) (P : List ℤ) (h : ℤ) (b r : ℕ) : ℝ :=
  ∑ i : Fin (4^b), volume.real (meshBin a c (P.length+b) i) *
    (activeMass (meshBin a c (P.length+b) i) (P++List.replicate b h))^r

theorem gridMoment_zero (a c : ℝ) (P : List ℤ) (h : ℤ) (r : ℕ) :
    gridMoment a c P h 0 r = volume.real (meshBin a c P.length 0) *
      (activeMass (meshBin a c P.length 0) P)^r := by
  simp [gridMoment]

theorem gridMoment_nonneg (a c : ℝ) (P : List ℤ) (h : ℤ) (b r : ℕ) :
    0 ≤ gridMoment a c P h b r :=
  sum_nonneg fun _ _ => mul_nonneg (ENNReal.toReal_nonneg) (pow_nonneg (activeMass_nonneg _ _) _)

theorem gridMoment_step (a c : ℝ) (P : List ℤ) (h : ℤ) (b v : ℕ)
    (hv : v ≤ P.length+b) {r : ℕ} (hr : 0 < r) {C ρ : ℝ} (hm : SpatialMoment h r C ρ)
    (hc : 0 < c) (hc' : c ≤ 1/2) (hstrip : meshBin a c P.length 0 ⊆ strip) :
    gridMoment a c P h (b+v) r ≤ (((3:ℝ)^r*C)/c) * ρ^v * gridMoment a c P h b r := by
  let m := P.length+b
  let Q := P++List.replicate b h
  have hQ : Q.length = m := by simp [Q, m]
  let e : Fin (4^b) × Fin (4^v) ≃ Fin (4^(b+v)) :=
    finProdFinEquiv.trans (Fin.castOrderIso (pow_add 4 b v).symm).toEquiv
  have he (z : Fin (4^b) × Fin (4^v)) : (e z).val = z.1.val*4^v+z.2.val := by
    dsimp [e, finProdFinEquiv, Fin.castOrderIso]
    ac_rfl
  unfold gridMoment
  rw [← (e.sum_comp fun i => volume.real (meshBin a c (P.length+(b+v)) i) *
    (activeMass (meshBin a c (P.length+(b+v)) i) (P++List.replicate (b+v) h))^r), Fintype.sum_prod_type]
  simp_rw [he, ← Nat.add_assoc, List.replicate_add, ← List.append_assoc]
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  let B := meshBin a c m i
  let U := a+((i:ℝ)+1)*meshWidth c m
  have hU : U ∈ B := ⟨by dsimp [U,B,meshBin]; nlinarith only [meshWidth_pos hc m], le_rfl⟩
  have hB : B ⊆ strip := by
    have hsub := meshBin_child_subset (a := a) hc P.length b 0 i
    simpa only [zero_mul, zero_add, B, m] using hsub.trans hstrip
  let kids (j : Fin (4^v)) := meshBin a c (m+v) ((i:ℕ)*4^v+j)
  have hblock := block_estimate Q h v (by simpa only [hQ] using hv) hr hm kids hU hB hc'
    (by simpa only [hQ,meshWidth] using meshBin_diameter (a := a) hc m i)
    (meshBin_child_subset hc m v i) (fun _ => measurableSet_Ioc)
    (by
      intro j j' hne
      dsimp [kids]
      apply meshBin_disjoint hc (m+v)
      intro hj
      exact hne (Fin.ext (by omega)))
    (fun j => by simpa only [hQ,meshWidth] using meshBin_diameter (a := a) hc (m+v) ((i:ℕ)*4^v+j))
  simp only [hQ] at hblock
  refine hblock.trans_eq ?_
  rw [meshBin_volume hc]
  unfold meshWidth
  field_simp
  ring

end Favard.TiltedPositiveAngular

#print axioms Favard.TiltedPositiveAngular.gridMoment_step
