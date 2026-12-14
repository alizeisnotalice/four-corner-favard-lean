import Favard.PackedDualWindow

/-! Replicate original cell weights over four consecutive edge lanes. -/

namespace Favard.DualRows

open PackedLanes

private theorem constant_eq_pack {w n c : Nat} (hw : 0 < w) :
    constant w n c = pack w n (fun _ => c) := by
  simp only [constant, ones_eq_pack hw, pack_scale, Nat.mul_one]

def signedWeightPacket (w n : Nat) (r : Template) (e : Int) : Nat :=
  let lo := min n ((-(r.R:Int)-e).toNat)
  let hi := min n (((r.R:Int)-e).toNat)
  constant w lo 1 + 2^(w*lo) *
    (signedLimbPacket w (hi-lo) r.weights (e+lo) + 2^(w*(hi-lo)) * constant w (n-hi) 1)

theorem signedWeightPacket_eq {w n : Nat} (r : Template) (e : Int) (hw : 32 ≤ w) (hn : n ≤ 256) :
    signedWeightPacket w n r e = pack w n (fun i => cellWeight r (e+i)) := by
  let lo := min n ((-(r.R:Int)-e).toNat)
  let hi := min n (((r.R:Int)-e).toNat)
  have hlo : lo ≤ hi := by dsimp [lo, hi]; omega
  have hhi : hi ≤ n := min_le_left ..
  have hn' : lo+(hi-lo + (n-hi)) = n := by omega
  have hp : 0 < w := by omega
  let f : Nat → Nat := fun i => cellWeight r (e+i)
  change constant w lo 1 + 2^(w*lo) *
    (signedLimbPacket w (hi-lo) r.weights (e+lo) + 2^(w*(hi-lo)) * constant w (n-hi) 1) = pack w n f
  have hleft : constant w lo 1 = pack w lo f := by
    rw [constant_eq_pack hp]
    apply pack_congr
    intro i h
    have hh : e+(i:Int) < -(r.R:Int) := by dsimp [lo] at h; omega
    have hs : ¬ edgeAbs (e+i) < r.R := by
      simp only [edgeAbs, ite_eq_right (show ¬ 0 ≤ e+(i:Int) by omega)]
      omega
    simp only [f, cellWeight, hs, ite_false]
  have hmid : signedLimbPacket w (hi-lo) r.weights (e+lo) =
      pack w (hi-lo) (fun i => f (lo+i)) := by
    rw [signedLimbPacket_eq _ hw (by omega)]
    apply pack_congr
    intro i h
    have hl : -(r.R:Int) ≤ e+((lo+i:Nat):Int) := by dsimp [lo] at h ⊢; omega
    have hr : e+((lo+i:Nat):Int) < r.R := by dsimp [hi] at h; omega
    have hs : edgeAbs (e+((lo+i:Nat):Int)) < r.R := by unfold edgeAbs; split <;> omega
    have he : e+(lo:Int)+(i:Int) = e+((lo+i:Nat):Int) := by omega
    simp only [f, cellWeight, he, hs, ite_true]
  have hright : constant w (n-hi) 1 =
      pack w (n-hi) (fun i => f (lo+(hi-lo+i))) := by
    rw [constant_eq_pack hp]
    apply pack_congr
    intro i h
    have hh : (r.R:Int) ≤ e+((lo+(hi-lo+i):Nat):Int) := by
      have hidx : lo+(hi-lo+i) = hi+i := by omega
      rw [hidx]
      dsimp [hi] at h ⊢
      omega
    have hs : ¬ edgeAbs (e+((lo+(hi-lo+i):Nat):Int)) < r.R := by
      simp only [edgeAbs, ite_eq_left (show 0 ≤ e+((lo+(hi-lo+i):Nat):Int) by omega)]
      omega
    simp only [f, cellWeight, hs, ite_false]
  rw [hleft, hmid, hright]
  conv_rhs => rw [← hn', pack_concat w lo, pack_concat w (hi-lo)]

private def fourMask (w : Nat) : Nat := 1 + 2^w + 2^(w+w) + 2^(w+w+w)

private theorem pack_const_four (w c : Nat) :
    fourMask w * c = pack w 4 (fun _ => c) := by
  simp only [fourMask, pack, Nat.mul_zero, Nat.add_zero, Nat.add_mul, Nat.one_mul,
    Nat.pow_add, Nat.mul_add]
  ac_rfl

private theorem pack_repeated (w m : Nat) (f : Nat → Nat) :
    pack (w*4) m (fun i => fourMask w * f i) = pack w (4*m) (fun i => f (i/4)) := by
  induction m generalizing f with
  | zero => simp [pack]
  | succ m ih =>
    have hlen : 4*(m+1) = 4+4*m := by omega
    conv_rhs => rw [hlen, pack_concat w 4]
    rw [pack]
    congr 1
    · rw [pack_const_four]
      exact pack_congr _ _ (fun i hi => by rw [Nat.div_eq_of_lt hi])
    · apply congrArg (fun x => 2^(w*4) * x)
      rw [ih (fun i => f (i+1))]
      apply pack_congr
      intro i hi
      congr 1
      omega

def edgeWeightPacket (w n : Nat) (r : Template) (e : Int) : Nat :=
  let t := (e%4).toNat
  let m := (n+t+3)/4
  window w n (fourMask w * signedWeightPacket (w*4) m r (e/4)) t

theorem edgeWeightPacket_eq {w n : Nat} (r : Template) (e : Int) (hw : 32 ≤ w) (hn : n ≤ 256) :
    edgeWeightPacket w n r e = pack w n (fun i => cellWeight r ((e+i)/4)) := by
  let t := (e%4).toNat
  let m := (n+t+3)/4
  have ht : t < 4 := by dsimp [t]; omega
  have hm : m ≤ 256 := by dsimp [m]; omega
  have hlen : t+n ≤ 4*m := by dsimp [m]; omega
  change window w n (fourMask w * signedWeightPacket (w*4) m r (e/4)) t = _
  rw [signedWeightPacket_eq _ _ (by omega) hm, pack_scale, pack_repeated]
  have hb (k : Int) : cellWeight r k < 2^w := by
    unfold cellWeight
    split
    · exact (lane_lt 32 ..).trans_le (Nat.pow_le_pow_right (by decide) hw)
    · exact (show 1 < 2^32 by decide).trans_le (Nat.pow_le_pow_right (by decide) hw)
  rw [← pack_lanes (fits_window ..)]
  apply pack_congr
  intro i hi
  rw [lane_window hi, lane_pack (fun j _ => hb _) (show t+i < 4*m by omega)]
  congr 1
  dsimp [t]
  omega

end Favard.DualRows
