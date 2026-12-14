import Favard.DualRowsPacked

/-! Check the cell assertions using two narrower exact packed windows. -/
namespace Favard.DualRows

def splitCellVec (r : Template) (n : ℕ) (e : ℤ) : Bool :=
  let k := n/2
  cellVec r k e && cellVec r (n-k) (e+k)

theorem splitCellVec_sound {r : Template} {n : ℕ} {e : ℤ} (hab : r.A ≤ r.B)
    (h : splitCellVec r n e = true) {i : ℕ} (hi : i < n) : dualOK r (e+i) = true := by
  simp only [splitCellVec, Bool.and_eq_true] at h
  by_cases hj : i < n/2
  · exact cellVec_sound hab h.1 hj
  · have hh := cellVec_sound hab h.2 (show i-n/2 < n-n/2 by omega)
    have he : e+((n/2:ℕ):ℤ)+((i-n/2:ℕ):ℤ) = e+(i:ℤ) := by omega
    simpa only [he] using hh

private theorem packetAt {test : ℕ → ℕ → Bool} {total n : ℕ}
    (h : checkedPackets test total n) {k : ℕ} (hk : k < n) :
    test (min 256 (total-256*k)) (256*k) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt|rfl
    · exact ih h.1 hlt
    · exact h.2

private theorem packetsCover {test : ℕ → ℕ → Bool} {total : ℕ}
    (h : checkedPackets test total ((total+255)/256)) {i : ℕ} (hi : i < total) :
    ∃ j k : ℕ, i = 256*k+j ∧ j < min 256 (total-256*k) ∧
      test (min 256 (total-256*k)) (256*k) = true := by
  have hsplit := Nat.div_add_mod i 256
  have hmod := Nat.mod_lt i (by decide : 0 < 256)
  exact ⟨i%256, i/256, by omega, by omega, packetAt h (by omega)⟩

private theorem blocksOfForall {f : ℕ → Bool} {n : ℕ}
    (h : ∀ i, i < 32*n → f i = true) : checkedBlocks f n := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih (fun i hi => h i (by omega)), List.all_eq_true.mpr ?_⟩
    intro i hi
    have hlt := List.mem_range.mp hi
    exact h _ (by omega)

theorem checked_packed_vertices_split (r : Template) (nodes : ℕ)
    (hsize : 0 < r.R ∧ r.R%32 = 0) (hD : 0 < r.D ∧ r.D ≤ 2^32)
    (hrange : r.R ≤ r.A ∧ r.A < r.B ∧ 2*r.B ≤ 3*r.R)
    (hp : checkedBlocks (posTest r) (r.R/32))
    (hv : checkedPackets (fun n e => vertexVec r nodes n e) (4*r.R+1) ((4*r.R+256)/256))
    (he : checkedPackets (fun n e => edgeBoundVec r nodes n e) (4*r.R) ((4*r.R+255)/256))
    (hc : checkedPackets (fun n e => splitCellVec r n e) r.R ((r.R+255)/256)) : Checked r := by
  refine ⟨hsize,hrange,hp,blocksOfForall ?_,blocksOfForall ?_⟩
  · have hv' (i : ℕ) (hi : i < 4*r.R+1) :
        unit*numerator r i ≤ vertexBound nodes i * sum16 (lower r i) := by
      obtain ⟨j,k,rfl,hj,h⟩ := packetsCover hv hi
      simpa only [Nat.cast_add] using vertexVec_sound hD.1 hD.2 hrange.2.1.le h hj
    intro i hi
    rw [edgeTest_reflect]
    apply ratioOK_from_vertices r (vertexBound nodes) _ (hv' i (by omega))
      (by simpa only [Nat.cast_succ] using hv' (i+1) (by omega))
    obtain ⟨j,k,rfl,hj,h⟩ := packetsCover he (show i < 4*r.R by omega)
    simpa only [Nat.cast_add] using edgeBoundVec_sound h hj
  · intro i hi
    obtain ⟨j,k,rfl,hj,h⟩ := packetsCover hc (show i < r.R by omega)
    have hh := splitCellVec_sound hrange.2.1.le h hj
    simpa only [cellTest_reflect, Nat.cast_add] using hh

end Favard.DualRows
