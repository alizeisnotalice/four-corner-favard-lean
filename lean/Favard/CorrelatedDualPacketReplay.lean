import Favard.CorrelatedDualEdgePackets
import Favard.CorrelatedDualCellPackets

/-! Combine the packet tests with the symbolic signed-reflection proof. -/
namespace Favard.DualCorrelated

open DualRows (Template limb checkRange checkedBlocks checkedPackets)

private theorem pointToBlocks {test : ℕ → Bool} {n : ℕ} (h : ∀ i < 32*n, test i = true) :
    checkedBlocks test n := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih (fun i hi => h i (by omega)), List.all_eq_true.mpr ?_⟩
    intro i hi
    have hi' := List.mem_range.mp hi
    exact h _ (by omega)

private theorem checkedPacketAt {test : ℕ → ℕ → Bool} {total n : ℕ}
    (h : checkedPackets test total n) {k : ℕ} (hk : k < n) :
    test (min 256 (total-256*k)) (256*k) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt|rfl
    · exact ih h.1 hlt
    · exact h.2

private theorem checkedPacketCover {test : ℕ → ℕ → Bool} {total : ℕ}
    (h : checkedPackets test total ((total+255)/256)) {i : ℕ} (hi : i < total) :
    ∃ j k : ℕ, i = 256*k+j ∧ j < min 256 (total-256*k) ∧
      test (min 256 (total-256*k)) (256*k) = true := by
  have hsplit := Nat.div_add_mod i 256
  have hmod := Nat.mod_lt i (by decide : 0 < 256)
  exact ⟨i%256,i/256,by omega,by omega,checkedPacketAt h (by omega)⟩

def cellSplitPacketOK (r : Template) (n e : ℕ) : Bool :=
  if n ≤ 128 then cellPacketOK r n e
  else cellPacketOK r 128 e && cellPacketOK r (n-128) ((e:ℤ)+128)

private theorem cellSplitPacketOK_sound {r : Template} {n e : ℕ} (hab : r.A ≤ r.B)
    (h : cellSplitPacketOK r n e = true) {i : ℕ} (hi : i < n) :
    cellOK r 115313 100000 ((e+i:ℕ):ℤ) = true := by
  unfold cellSplitPacketOK at h
  split at h
  · simpa only [Int.natCast_add] using cellPacketOK_sound hab h hi
  · rw [Bool.and_eq_true] at h
    by_cases h' : i < 128
    · simpa only [Int.natCast_add] using cellPacketOK_sound hab h.1 h'
    · have hh := cellPacketOK_sound hab h.2 (show i-128<n-128 by omega)
      rw [show (e:ℤ)+128+(↑(i-128):ℤ)=((e+i:ℕ):ℤ) by omega] at hh
      exact hh

theorem checked_of_packets (r : Template) (M : ℕ) (hsize : r.R = r.D*M ∧ 0 < r.D ∧
    (12:ℤ) ∣ (r.D:ℤ) ∧ 0 < M) (h32 : r.R%32=0) (hD : r.D ≤ 2^32)
    (hband : r.R ≤ r.A ∧ r.A < r.B ∧ 2*r.B ≤ 3*r.R)
    (hp : checkRange (fun k => decide (0 < limb r.ordinates k)) 0 M = true)
    (hEnd : limb r.ordinates M = 0)
    (he : checkedPackets (edgePacketOK r) (4*r.R) ((4*r.R+255)/256))
    (hc : checkedPackets (cellSplitPacketOK r) r.R ((r.R+255)/256)) :
    Checked r M 115313 100000 := by
  apply checked_of_blocks r M 115313 100000 hsize h32 hband (by decide) hp
  · apply pointToBlocks
    intro i hi
    obtain ⟨j,k,rfl,hj,h⟩ := checkedPacketCover he (show i < 4*r.R by omega)
    exact edgePacketOK_sound hsize.1 hsize.2.1 hD hEnd (min_le_left ..) h hj
  · apply pointToBlocks
    intro i hi
    obtain ⟨j,k,rfl,hj,h⟩ := checkedPacketCover hc (show i < r.R by omega)
    exact cellSplitPacketOK_sound hband.2.1.le h hj

end Favard.DualCorrelated
