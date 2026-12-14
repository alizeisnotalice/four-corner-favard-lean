import Favard.PackedDual515516Fast

/-! Keep the widened coefficient windows below the 256-lane fast-path limit. -/
namespace Favard.DualRows

def cellSplitVec (r : Template) (n : Nat) (e : Int) : Bool :=
  let m := min n 128
  cellVec r m e && cellVec r (n-m) (e+m)

theorem cellSplitVec_sound {r : Template} {n : Nat} {e : Int} (hab : r.A ≤ r.B)
    (h : cellSplitVec r n e = true) {i : Nat} (hi : i < n) : dualOK r (e+i) = true := by
  let m := min n 128
  change (cellVec r m e && cellVec r (n-m) (e+m)) = true at h
  have ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  by_cases hx : i < m
  · exact cellVec_sound hab h₁ hx
  · have hh := cellVec_sound hab h₂ (show i-m < n-m by omega)
    rw [show e+(m:Int)+(↑(i-m):Int) = e+(i:Int) by omega] at hh
    exact hh

private theorem packetAt {test : Nat → Nat → Bool} {total n k : Nat}
    (hs : checkedPackets test total n) (hk : k < n) :
    test (min 256 (total-256*k)) (256*k) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt|rfl
    · exact ih hs.1 hlt
    · exact hs.2

private theorem packetCover {test : Nat → Nat → Bool} {total : Nat}
    (hs : checkedPackets test total ((total+255)/256)) {i : Nat} (hi : i < total) :
    ∃ j k : Nat, i = 256*k+j ∧ j < min 256 (total-256*k) ∧
      test (min 256 (total-256*k)) (256*k) = true := by
  have hdiv := Nat.div_add_mod i 256
  have hmod := Nat.mod_lt i (by decide : 0 < 256)
  exact ⟨i%256, i/256, by omega, by omega, packetAt hs (by omega)⟩

private theorem pointToBlocksSplit {test : Nat → Bool} {n : Nat}
    (h : ∀ i < 32*n, test i = true) : checkedBlocks test n := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih (fun i hi => h i (by omega)), List.all_eq_true.mpr ?_⟩
    intro i hi
    have hi' := List.mem_range.mp hi
    exact h _ (by omega)

theorem checked_packed_split_cells (r : Template) (nodes : Nat) (hsize : 0 < r.R ∧ r.R%32 = 0)
    (hD : 0 < r.D ∧ r.D ≤ 2^32)
    (hrange : r.R ≤ r.A ∧ r.A < r.B ∧ 2*r.B ≤ 3*r.R)
    (hp : checkedBlocks (posTest r) (r.R/32))
    (hv : checkedPackets (fun n e => vertexVec r nodes n e) (4*r.R+1) ((4*r.R+256)/256))
    (he : checkedPackets (fun n e => edgeBoundVec r nodes n e) (4*r.R) ((4*r.R+255)/256))
    (hc : checkedPackets (fun n e => cellSplitVec r n e) r.R ((r.R+255)/256)) : Checked r := by
  refine ⟨hsize, hrange, hp, pointToBlocksSplit ?_, pointToBlocksSplit ?_⟩
  · have hv' (i : Nat) (hi : i < 4*r.R+1) :
        unit*numerator r (i:Int) ≤ vertexBound nodes i * sum16 (lower r i) := by
      obtain ⟨j,k,rfl,hj,h⟩ := packetCover hv hi
      simpa only [Nat.cast_add] using vertexVec_sound hD.1 hD.2 hrange.2.1.le h hj
    intro i hi
    rw [edgeTest_reflect]
    apply ratioOK_from_vertices r (vertexBound nodes) _ (hv' i (by omega))
      (by simpa only [Nat.cast_succ] using hv' (i+1) (by omega))
    obtain ⟨j,k,rfl,hj,h⟩ := packetCover he (show i < 4*r.R by omega)
    simpa only [Nat.cast_add] using edgeBoundVec_sound h hj
  · intro i hi
    obtain ⟨j,k,rfl,hj,h⟩ := packetCover hc (show i < r.R by omega)
    simpa only [cellTest_reflect, Nat.cast_add] using cellSplitVec_sound hrange.2.1.le h hj

end Favard.DualRows
