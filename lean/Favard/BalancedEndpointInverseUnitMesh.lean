import Favard.BalancedEndpointInverseData
import Favard.DualRowsSegments

/-! Read unit-mesh spline samples from the packed ordinate table. -/
namespace Favard.BalancedEndpointInverse
open PackedLanes
set_option maxRecDepth 8000

private def w : ℕ := 256

private def depth (n : ℕ) : ℕ :=
  if n ≤ 128 then 7 else if n ≤ 256 then 8 else 9

private theorem depth_covers {n : ℕ} (hn : n ≤ 512) : n ≤ 2^depth n := by
  unfold depth
  split <;> first | assumption | split <;> assumption

private def rawWindow (r : Template) (n start : ℕ) : ℕ :=
  window 32 n r.ordinates start

private def forward (r : Template) (n start : ℕ) : ℕ :=
  window w n (widenPow2 32 w (rawWindow r n start) (depth n)) 0

private theorem forward_eq (r : Template) (n start : ℕ) (hn : n ≤ 512) :
    forward r n start = pack w n (fun i => limb r.ordinates (start+i)) := by
  unfold forward
  rw [← pack_lanes (fits_window ..)]
  apply pack_congr
  intro i hi
  rw [lane_window hi, Nat.zero_add,
    lane_widenPow2 (by decide : 32 ≤ w) (hi.trans_le (depth_covers hn)), rawWindow, lane_window hi]
  rfl

private def backward (r : Template) (n stop : ℕ) : ℕ :=
  let d := depth n
  window w n (reversePow2 32 w (rawWindow r n (stop-n)) d) (2^d-n)

private theorem backward_eq (r : Template) (n stop : ℕ) (hn : n ≤ 512) (hs : n ≤ stop) :
    backward r n stop = pack w n (fun i => limb r.ordinates (stop-1-i)) := by
  unfold backward
  rw [← pack_lanes (fits_window ..)]
  apply pack_congr
  intro i hi
  have hh := depth_covers hn
  rw [lane_window hi,
    lane_reversePow2 (by decide : 32 ≤ w) (show 2^depth n-n+i < 2^depth n by omega),
    show 2^depth n-1-(2^depth n-n+i) = n-1-i by omega,
    rawWindow, lane_window (by omega : n-1-i < n)]
  change limb r.ordinates (stop-n+(n-1-i)) = _
  congr 1
  omega

private theorem knot_unit {r : Template} (hD : r.D = 1) {x : ℤ} (hx : x.natAbs < r.R) :
    knot r x = limb r.ordinates x.natAbs := by
  simp [knot, hD, Nat.not_le_of_lt hx, Nat.mod_one]

private def oldWindow (r : Template) (n : ℕ) (e : ℤ) : ℕ :=
  DualRows.knotSpanPack w ⟨r.R,r.D,r.A,r.B,r.ordinates,0,0⟩ n n e

private theorem oldWindow_eq (r : Template) (n : ℕ) (e : ℤ) (hd : 0 < r.D) :
    oldWindow r n e = pack w n (fun i => knot r (e+i)) :=
  DualRows.knotSpanPack_eq w ⟨r.R,r.D,r.A,r.B,r.ordinates,0,0⟩ (by decide) hd n n e le_rfl

def unitKnotWindow (r : Template) (n : ℕ) (e : ℤ) : ℕ :=
  if r.D = 1 ∧ n ≤ 512 then
    if 0 ≤ e ∧ e.toNat+n ≤ r.R then forward r n e.toNat
    else if e < 0 ∧ n ≤ e.natAbs+1 ∧ e.natAbs < r.R then backward r n (e.natAbs+1)
    else oldWindow r n e
  else oldWindow r n e

theorem unitKnotWindow_eq (r : Template) (n : ℕ) (e : ℤ) (hd : 0 < r.D) :
    unitKnotWindow r n e = pack w n (fun i => knot r (e+i)) := by
  unfold unitKnotWindow
  split
  · next h =>
    split
    · next hpos =>
      rw [forward_eq _ _ _ h.2]
      apply pack_congr
      intro i hi
      have he : (e+(i:ℤ)).natAbs = e.toNat+i := by omega
      rw [knot_unit h.1 (by rw [he]; omega), he]
    · split
      · next hneg =>
        rw [backward_eq _ _ _ h.2 hneg.2.1]
        apply pack_congr
        intro i hi
        have he : (e+(i:ℤ)).natAbs = e.natAbs+1-1-i := by omega
        rw [knot_unit h.1 (by rw [he]; omega), he]
      · exact oldWindow_eq r n e hd
  · exact oldWindow_eq r n e hd

end Favard.BalancedEndpointInverse
