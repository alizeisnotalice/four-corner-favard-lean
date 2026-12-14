import Favard.DualRowsPacketShards
import Favard.PackedDualNumerator

/-! Packed fast paths for the exterior certificates, equivalent to the original tests. -/
namespace Favard.DualRows

open PackedLanes

def vertexAffineVec (r : Template) (nodes n : Nat) (e : Int) : Bool :=
  leAll 160 n (unit * numeratorAffinePacket 160 n r e)
    (mulBits 160 n (denominatorVec r n e) (vertexRatiosVec nodes n e) 32)

theorem vertexAffineVec_eq (r : Template) (nodes n : Nat) (e : Int)
    (hD : 0 < r.D) (hDiv : r.D ∣ r.R) (hEnd : limb r.ordinates (r.R/r.D) = 0) :
    vertexAffineVec r nodes n e = vertexVec r nodes n e := by
  rw [vertexAffineVec, numeratorAffinePacket_eq 160 n r e (by decide) hD hDiv hEnd]
  rfl

def positiveLimbVec (a n : Nat) : Bool :=
  let x := window 32 n a 0
  allLt 32 n x 31 && leAll 32 n (constant 32 n 1) x

private theorem positiveLimbVec_sound {a n : Nat} (h : positiveLimbVec a n = true)
    {i : Nat} (hi : i < n) : 0 < limb a i := by
  let x := window 32 n a 0
  change (allLt 32 n x 31 && leAll 32 n (constant 32 n 1) x) = true at h
  have ⟨hbit, hle⟩ := Bool.and_eq_true_iff.mp h
  have hh := leAll_sound (by decide : 0 < 32)
    (fits_constant (by decide : 0 < 32) (by decide : 1 < 2^32))
    (fits_window 32 n a 0)
    (fun j hj => by rw [lane_constant (by decide : 0 < 32) (by decide : 1 < 2^32) hj]; decide)
    (fun j hj => allLt_sound (by decide : 0 < 32) (by decide : 31 ≤ 32) hbit hj) hle hi
  rw [lane_constant (by decide : 0 < 32) (by decide : 1 < 2^32) hi, lane_window hi, Nat.zero_add] at hh
  exact hh

private theorem pointToBlocks {test : Nat → Bool} {n : Nat}
    (h : ∀ i < 32*n, test i = true) : checkedBlocks test n := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih (fun i hi => h i (by omega)), List.all_eq_true.mpr ?_⟩
    intro i hi
    have hi' := List.mem_range.mp hi
    exact h _ (by omega)

theorem checkedPos_fromPositiveLimbs (r : Template) (hD : 0 < r.D) (hDiv : r.D ∣ r.R)
    (hOrdinates : positiveLimbVec r.ordinates (r.R/r.D) = true)
    (hWeights : positiveLimbVec r.weights r.R = true) : checkedBlocks (posTest r) (r.R/32) := by
  apply pointToBlocks
  intro i hi
  have hR : i < r.R := by omega
  have hq : i/r.D < r.R/r.D := by
    apply (Nat.div_lt_iff_lt_mul hD).2
    rwa [Nat.div_mul_cancel hDiv]
  have hg := positiveLimbVec_sound hOrdinates hq
  have hw := positiveLimbVec_sound hWeights hR
  have hknot : 0 < knot r (i:Int) := by
    simp only [knot, Int.natAbs_natCast, Nat.not_le_of_gt hR, ite_false]
    have ht := Nat.mod_lt i hD
    exact (Nat.mul_pos (by omega) hg).trans_le (Nat.le_add_right ..)
  have hweight : 0 < cellWeight r (i:Int) := by
    have hidx : edgeAbs (i:Int) = i := by simp [edgeAbs]
    rwa [cellWeight, hidx, ite_eq_left hR]
  exact decide_eq_true ⟨hknot, hweight⟩

end Favard.DualRows
