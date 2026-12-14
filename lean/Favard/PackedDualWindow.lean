import Favard.DualRowsData
import Favard.PackedLanesRepack

/-! Read contiguous signed packets from the original 32-bit limb tables. -/

namespace Favard.DualRows

open PackedLanes

private theorem limb_eq_lane (a i : Nat) : limb a i = lane 32 a i := rfl

def forwardLimbPacket (w n a start : Nat) : Nat :=
  if n = 0 then 0 else
    window w n (widenPow2 32 w (window 32 n a start) 8) 0

theorem forwardLimbPacket_eq {w n a start : Nat} (hw : 32 ≤ w) (hn : n ≤ 256) :
    forwardLimbPacket w n a start = pack w n (fun i => limb a (start+i)) := by
  by_cases h0 : n = 0
  · simp [h0, forwardLimbPacket, pack]
  · simp only [forwardLimbPacket, h0, ite_false]
    rw [← pack_lanes (fits_window ..)]
    apply pack_congr
    intro i hi
    rw [lane_window hi, Nat.zero_add, lane_widenPow2 hw (show i < 2^8 by omega),
      lane_window hi, limb_eq_lane]

def backwardLimbPacket (w n a stop : Nat) : Nat :=
  if n = 0 then 0 else
    window w n (reversePow2 32 w (window 32 n a (stop-n)) 8) (256-n)

/-- `stop` is the exclusive positive endpoint of the reversed source interval. -/
theorem backwardLimbPacket_eq {w n a stop : Nat} (hw : 32 ≤ w) (hn : n ≤ 256)
    (hs : n ≤ stop) :
    backwardLimbPacket w n a stop = pack w n (fun i => limb a (stop-1-i)) := by
  by_cases h0 : n = 0
  · simp [h0, backwardLimbPacket, pack]
  · simp only [backwardLimbPacket, h0, ite_false]
    rw [← pack_lanes (fits_window ..)]
    apply pack_congr
    intro i hi
    rw [lane_window hi, lane_reversePow2 hw (show 256-n+i < 2^8 by omega),
      show 2^8-1-(256-n+i) = n-1-i by omega, lane_window (by omega : n-1-i < n), limb_eq_lane]
    congr 1
    omega

def signedLimbPacket (w n a : Nat) (e : Int) : Nat :=
  if 0 ≤ e then forwardLimbPacket w n a e.toNat else
    let stop := e.natAbs
    if n ≤ stop then backwardLimbPacket w n a stop else
      backwardLimbPacket w stop a stop + 2^(w*stop) * forwardLimbPacket w (n-stop) a 0

theorem signedLimbPacket_eq {w n a : Nat} (e : Int) (hw : 32 ≤ w) (hn : n ≤ 256) :
    signedLimbPacket w n a e = pack w n (fun i => limb a (edgeAbs (e+i))) := by
  by_cases he : 0 ≤ e
  · rw [signedLimbPacket, ite_eq_left he, forwardLimbPacket_eq hw hn]
    apply pack_congr
    intro i hi
    have h : 0 ≤ e+(i:Int) := by omega
    rw [edgeAbs, ite_eq_left h]
    congr 1
    omega
  · rw [signedLimbPacket, ite_eq_right he]
    by_cases hs : n ≤ e.natAbs
    · rw [ite_eq_left hs, backwardLimbPacket_eq hw hn hs]
      apply pack_congr
      intro i hi
      have h : ¬ 0 ≤ e+(i:Int) := by omega
      rw [edgeAbs, ite_eq_right h]
      congr 1
      omega
    · rw [ite_eq_right hs, backwardLimbPacket_eq hw (by omega) (Nat.le_refl _),
        forwardLimbPacket_eq hw (by omega)]
      conv_rhs => rw [← Nat.add_sub_of_le (show e.natAbs ≤ n by omega), pack_concat]
      congr 1
      · apply pack_congr
        intro i hi
        have h : ¬ 0 ≤ e+(i:Int) := by omega
        rw [edgeAbs, ite_eq_right h]
        congr 1
        omega
      · apply congrArg (fun x => 2^(w*e.natAbs) * x)
        apply pack_congr
        intro i hi
        have h : 0 ≤ e+((e.natAbs+i:Nat):Int) := by omega
        rw [edgeAbs, ite_eq_left h, Nat.zero_add]
        congr 1
        omega

def signedRatioPacket (w n : Nat) (r : Template) (e : Int) : Nat :=
  signedLimbPacket w n r.ratios e

theorem signedRatioPacket_eq {w n : Nat} (r : Template) (e : Int) (hw : 32 ≤ w) (hn : n ≤ 256) :
    signedRatioPacket w n r e = pack w n (fun i => ratio r (e+i)) :=
  signedLimbPacket_eq e hw hn

/-- The right-hand side of the cell check only reads within the positive support. -/
theorem forwardWeightPacket_eq {w n start : Nat} (r : Template) (hw : 32 ≤ w)
    (hn : n ≤ 256) (hs : start+n ≤ r.R) :
    forwardLimbPacket w n r.weights start = pack w n (fun i => cellWeight r ((start:Int)+i)) := by
  rw [forwardLimbPacket_eq hw hn]
  apply pack_congr
  intro i hi
  have h : 0 ≤ (start:Int)+i := by omega
  have he : ((start:Int)+(i:Int)).toNat = start+i := by omega
  rw [cellWeight, edgeAbs, ite_eq_left h, he, ite_eq_left (by omega)]

end Favard.DualRows
