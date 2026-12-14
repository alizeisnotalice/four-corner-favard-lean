import Favard.BalancedEndpointInverseData
import Favard.PackedLanes

/-! Verifying positivity on the coarse knots and packed weight limbs. -/
namespace Favard.BalancedEndpointInverse
open Favard.PackedLanes

def positiveWeights (r : Template) (k : ℕ) : Bool :=
  let p := r.weights k
  allLt 32 256 p 31 && leAll 32 256 (constant 32 256 1) p

private theorem guardedPositiveLane {n p : ℕ}
    (h : (allLt 32 n p 31 && leAll 32 n (constant 32 n 1) p) = true)
    {j : ℕ} (hj : j < n) : 0 < lane 32 p j := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨hguard, hcmp⟩ := h
  have hfits : Fits 32 n p := by
    unfold allLt at hguard
    have hh := of_decide_eq_true hguard
    have hC : Fits 32 n (constant 32 n (2^31-1)) :=
      fits_constant (by decide) (by decide)
    exact hh ▸ Nat.lt_of_le_of_lt (Nat.and_le_right ..) hC
  have hb : BelowGuard 32 n p := by
    intro i hi
    exact allLt_sound (by decide) (by decide) hguard hi
  have hc : Fits 32 n (constant 32 n 1) := fits_constant (by decide) (by decide)
  have hcb : BelowGuard 32 n (constant 32 n 1) := by
    intro i hi
    rw [lane_constant (by decide) (by decide) hi]
    decide
  have h' := leAll_sound (by decide) hc hfits hcb hb hcmp hj
  rw [lane_constant (by decide : 0 < 32) (by decide : 1 < 2^32) hj] at h'
  exact h'

theorem weightBlockPositive {r : Template} {k : ℕ} (h : positiveWeights r k = true)
    {j : ℕ} (hj : j < 256) : 0 < limb (r.weights k) j :=
  guardedPositiveLane h hj

/-- Check positive source ordinates in a packet, with the final zero knot excluded. -/
def positiveOrdinates (r : Template) (start n : ℕ) : Bool :=
  let p := window 32 n r.ordinates start
  allLt 32 n p 31 && leAll 32 n (constant 32 n 1) p

theorem ordinateBlockPositive {r : Template} {start n : ℕ}
    (h : positiveOrdinates r start n = true) {j : ℕ} (hj : j < n) :
    0 < limb r.ordinates (start+j) := by
  have hp := guardedPositiveLane h hj
  rw [lane_window hj] at hp
  exact hp

theorem posTest_of_fineBounds {r : Template} {M : ℕ} (hD : 0 < r.D)
    (hR : r.R = M*r.D) (hdiv : r.R%256 = 0)
    (hg : ∀ j < M, 0 < limb r.ordinates j)
    (hw : ∀ k < r.R/256, positiveWeights r k = true) :
    checkedBlocks (posTest r) (r.R/32) := by
  apply checkedBlocks_of_range
  intro k hk
  have hk' : k < r.R := by omega
  apply decide_eq_true
  constructor
  · have hq : k/r.D < M := (Nat.div_lt_iff_lt_mul hD).mpr (hR ▸ hk')
    have hp := (Nat.mod_lt k hD)
    have hl := Nat.mul_pos (Nat.sub_pos_of_lt hp) (hg _ hq)
    unfold knot
    simp only [Int.natAbs_natCast, ite_eq_right (by omega : ¬r.R ≤ k)]
    omega
  · have hq : k/256 < r.R/256 := by omega
    have hp := weightBlockPositive (hw _ hq) (Nat.mod_lt k (by decide : 0 < 256))
    simpa [cellWeight,edgeAbs, hk', chunkLimb] using hp

/-- The auxiliary weights and source knots can both be checked in 256-lane packets. -/
theorem posTest_of_packets {r : Template} {M : ℕ} (hD : 0 < r.D)
    (hR : r.R = M*r.D) (hdiv : r.R%256 = 0)
    (hg : ∀ j < (M+255)/256, positiveOrdinates r (256*j) (min 256 (M-256*j)) = true)
    (hw : ∀ k < r.R/256, positiveWeights r k = true) :
    checkedBlocks (posTest r) (r.R/32) := by
  apply posTest_of_fineBounds hD hR hdiv _ hw
  intro j hj
  have hi : j/256 < (M+255)/256 := by omega
  have hm : j%256 < min 256 (M-256*(j/256)) := by omega
  have hp := ordinateBlockPositive (hg _ hi) hm
  simpa only [show 256*(j/256)+j%256 = j by omega] using hp

end Favard.BalancedEndpointInverse
