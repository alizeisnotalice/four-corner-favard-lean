import Favard.BalancedEndpointInverseData
import Favard.PackedLanesRepack

/-! Reading signed packed windows from the fixed-width inverse-moment tables. -/
namespace Favard.BalancedEndpointInverse
open PackedLanes
set_option maxRecDepth 8000

private def chunk (data : ℕ → ℕ) (k : ℕ) : ℕ :=
  window 32 256 (data k) 0

private theorem chunk_eq (data : ℕ → ℕ) (k : ℕ) :
    chunk data k = pack 32 256 (fun i => chunkLimb data (256*k+i)) := by
  unfold chunk
  rw [← pack_lanes (fits_window 32 256 (data k) 0)]
  apply pack_congr
  intro i hi
  have hd : (256*k+i)/256 = k := by omega
  have hm : (256*k+i)%256 = i := by omega
  rw [lane_window hi, Nat.zero_add, chunkLimb, hd, hm]
  rfl

private def chunks3 (data : ℕ → ℕ) (k : ℕ) : ℕ :=
    chunk data k + 2^(32*256) *
      (chunk data (k+1) + 2^(32*256) * chunk data (k+2))

private theorem chunks3_eq (data : ℕ → ℕ) (k : ℕ) :
    chunks3 data k = pack 32 768 (fun i => chunkLimb data (256*k+i)) := by
  unfold chunks3
  simp only [chunk_eq]
  conv_rhs => rw [show 768 = 256+(256+256) by decide, pack_concat, pack_concat]
  apply congrArg₂ Nat.add
  · rfl
  · apply congrArg (fun p : ℕ => 2^(32*256)*p)
    apply congrArg₂ Nat.add
    · apply pack_congr
      intro i _
      congr 1
      omega
    · apply congrArg (fun p : ℕ => 2^(32*256)*p)
      apply pack_congr
      intro i _
      congr 1
      omega

private def positiveSlice (n : ℕ) (data : ℕ → ℕ) (start : ℕ) : ℕ :=
  window 32 n (chunks3 data (start/256)) (start%256)

private theorem lane_positiveSlice (data : ℕ → ℕ) {n start i : ℕ} (hn : n ≤ 512) (hi : i < n) :
    lane 32 (positiveSlice n data start) i = chunkLimb data (start+i) := by
  have hidx : start%256+i < 768 := by omega
  have hb (j : ℕ) : chunkLimb data (256*(start/256)+j) < 2^32 :=
    lane_lt 32 _ _
  rw [positiveSlice, lane_window hi, chunks3_eq, lane_pack (fun j _ => hb j) hidx]
  congr 1
  omega

private def repackDepth (n : ℕ) : ℕ :=
  if n ≤ 128 then 7 else if n ≤ 256 then 8 else 9

private theorem le_repack_size {n : ℕ} (hn : n ≤ 512) : n ≤ 2^repackDepth n := by
  unfold repackDepth
  split <;> first | assumption | split <;> assumption

private def forwardPacket (w n : ℕ) (data : ℕ → ℕ) (start : ℕ) : ℕ :=
  window w n (widenPow2 32 w (positiveSlice n data start) (repackDepth n)) 0

private theorem forwardPacket_eq (data : ℕ → ℕ) (start : ℕ) {w n : ℕ}
    (hw : 32 ≤ w) (hn : n ≤ 512) :
    forwardPacket w n data start = pack w n (fun i => chunkLimb data (start+i)) := by
  unfold forwardPacket
  rw [← pack_lanes (fits_window ..)]
  apply pack_congr
  intro i hi
  rw [lane_window hi, Nat.zero_add, lane_widenPow2 hw (hi.trans_le (le_repack_size hn)),
    lane_positiveSlice data hn hi]

private def backwardPacket (w n : ℕ) (data : ℕ → ℕ) (stop : ℕ) : ℕ :=
  let d := repackDepth n
  window w n (reversePow2 32 w (positiveSlice n data (stop-n)) d) (2^d-n)

private theorem backwardPacket_eq (data : ℕ → ℕ) (stop : ℕ) {w n : ℕ}
    (hw : 32 ≤ w) (hn : n ≤ 512) (hs : n ≤ stop) :
    backwardPacket w n data stop = pack w n (fun i => chunkLimb data (stop-1-i)) := by
  unfold backwardPacket
  rw [← pack_lanes (fits_window ..)]
  apply pack_congr
  intro i hi
  have hsize := le_repack_size hn
  rw [lane_window hi, lane_reversePow2 hw (show 2^repackDepth n-n+i < 2^repackDepth n by omega),
    show 2^repackDepth n-1-(2^repackDepth n-n+i) = n-1-i by omega,
    lane_positiveSlice data hn (by omega : n-1-i < n)]
  congr 1
  omega

def signedChunkPacket (w n : ℕ) (data : ℕ → ℕ) (e : ℤ) : ℕ :=
  if 0 ≤ e then forwardPacket w n data e.toNat else
    let stop := e.natAbs
    if n ≤ stop then backwardPacket w n data stop else
      backwardPacket w stop data stop + 2^(w*stop) * forwardPacket w (n-stop) data 0

theorem signedChunkPacket_eq (data : ℕ → ℕ) (e : ℤ) {w n : ℕ}
    (hw : 32 ≤ w) (hn : n ≤ 512) :
    signedChunkPacket w n data e = pack w n (fun i => chunkLimb data (edgeAbs (e+i))) := by
  by_cases he : 0 ≤ e
  · rw [signedChunkPacket, ite_eq_left he, forwardPacket_eq _ _ hw hn]
    apply pack_congr
    intro i hi
    have h : 0 ≤ e+(i:ℤ) := by omega
    rw [edgeAbs, ite_eq_left h]
    congr 1
    omega
  · rw [signedChunkPacket, ite_eq_right he]
    by_cases hs : n ≤ e.natAbs
    · rw [ite_eq_left hs, backwardPacket_eq _ _ hw hn hs]
      apply pack_congr
      intro i hi
      have h : ¬ 0 ≤ e+(i:ℤ) := by omega
      rw [edgeAbs, ite_eq_right h]
      congr 1
      omega
    · rw [ite_eq_right hs, backwardPacket_eq _ _ hw (by omega) (Nat.le_refl _),
        forwardPacket_eq _ _ hw (by omega)]
      conv_rhs => rw [← Nat.add_sub_of_le (show e.natAbs ≤ n by omega), pack_concat]
      congr 1
      · apply pack_congr
        intro i hi
        have h : ¬ 0 ≤ e+(i:ℤ) := by omega
        rw [edgeAbs, ite_eq_right h]
        congr 1
        omega
      · apply congrArg (fun x => 2^(w*e.natAbs) * x)
        apply pack_congr
        intro i hi
        have h : 0 ≤ e+((e.natAbs+i:ℕ):ℤ) := by omega
        rw [edgeAbs, ite_eq_left h, Nat.zero_add]
        congr 1
        omega

private theorem constant_eq_pack {w n c : Nat} (hw : 0 < w) :
    constant w n c = pack w n (fun _ => c) := by
  simp only [constant, ones_eq_pack hw, pack_scale, Nat.mul_one]

def signedWeightPacket (w n : Nat) (r : Template) (e : Int) : Nat :=
  let lo := min n ((-(r.R:Int)-e).toNat)
  let hi := min n (((r.R:Int)-e).toNat)
  constant w lo 1 + 2^(w*lo) *
    (signedChunkPacket w (hi-lo) r.weights (e+lo) + 2^(w*(hi-lo)) * constant w (n-hi) 1)

theorem signedWeightPacket_eq {w n : Nat} (r : Template) (e : Int) (hw : 32 ≤ w) (hn : n ≤ 512) :
    signedWeightPacket w n r e = pack w n (fun i => cellWeight r (e+i)) := by
  let lo := min n ((-(r.R:Int)-e).toNat)
  let hi := min n (((r.R:Int)-e).toNat)
  have hlo : lo ≤ hi := by dsimp [lo, hi]; omega
  have hhi : hi ≤ n := min_le_left ..
  have hn' : lo+(hi-lo + (n-hi)) = n := by omega
  have hp : 0 < w := by omega
  let f : Nat → Nat := fun i => cellWeight r (e+i)
  change constant w lo 1 + 2^(w*lo) *
    (signedChunkPacket w (hi-lo) r.weights (e+lo) + 2^(w*(hi-lo)) * constant w (n-hi) 1) = pack w n f
  have hleft : constant w lo 1 = pack w lo f := by
    rw [constant_eq_pack hp]
    apply pack_congr
    intro i h
    have hh : e+(i:Int) < -(r.R:Int) := by dsimp [lo] at h; omega
    have hs : ¬ edgeAbs (e+i) < r.R := by
      simp only [edgeAbs, ite_eq_right (show ¬ 0 ≤ e+(i:Int) by omega)]
      omega
    simp only [f, cellWeight, hs, ite_false]
  have hmid : signedChunkPacket w (hi-lo) r.weights (e+lo) =
      pack w (hi-lo) (fun i => f (lo+i)) := by
    rw [signedChunkPacket_eq _ _ hw (by omega)]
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

theorem edgeWeightPacket_eq {w n : Nat} (r : Template) (e : Int) (hw : 32 ≤ w) (hn : n ≤ 512) :
    edgeWeightPacket w n r e = pack w n (fun i => cellWeight r ((e+i)/4)) := by
  let t := (e%4).toNat
  let m := (n+t+3)/4
  have ht : t < 4 := by dsimp [t]; omega
  have hm : m ≤ 512 := by dsimp [m]; omega
  have hlen : t+n ≤ 4*m := by dsimp [m]; omega
  change window w n (fourMask w * signedWeightPacket (w*4) m r (e/4)) t = _
  rw [signedWeightPacket_eq _ _ (by omega) hm, pack_scale, pack_repeated]
  have hb (k : Int) : cellWeight r k < 2^w := by
    unfold cellWeight
    split
    · have hlimb : chunkLimb r.weights (edgeAbs k) < 2^32 := lane_lt 32 ..
      exact hlimb.trans_le (Nat.pow_le_pow_right (by decide) hw)
    · exact (show 1 < 2^32 by decide).trans_le (Nat.pow_le_pow_right (by decide) hw)
  rw [← pack_lanes (fits_window ..)]
  apply pack_congr
  intro i hi
  rw [lane_window hi, lane_pack (fun j _ => hb _) (show t+i < 4*m by omega)]
  congr 1
  dsimp [t]
  omega

end Favard.BalancedEndpointInverse
