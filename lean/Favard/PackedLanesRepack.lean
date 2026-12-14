import Favard.PackedLanes

/-! Balanced width conversion and reversal for power-of-two packets. -/

namespace Favard.PackedLanes

theorem pack_concat (w m n : Nat) (f : Nat → Nat) :
    pack w (m+n) f = pack w m f + 2^(w*m) * pack w n (fun i => f (m+i)) := by
  induction m generalizing f with
  | zero => simp [pack]
  | succ m ih =>
    rw [Nat.succ_add, pack, ih, pack, Nat.mul_add, Nat.mul_succ, Nat.pow_add]
    simp only [Nat.succ_add, Nat.add_succ]
    ac_rfl

/-- Repack `2^d` lanes at width `v`, keeping their order. -/
def widenPow2 (w v x : Nat) : Nat → Nat
  | 0 => lane w x 0
  | d+1 =>
    let half := 2^d
    widenPow2 w v (window w half x 0) d +
      2^(v*half) * widenPow2 w v (window w half x half) d

theorem widenPow2_eq_pack (w v x d : Nat) :
    widenPow2 w v x d = pack v (2^d) (lane w x) := by
  induction d generalizing x with
  | zero => simp [widenPow2, pack]
  | succ d ih =>
    have hlength : 2^(d+1) = 2^d+2^d := by rw [Nat.pow_succ, Nat.mul_two]
    rw [widenPow2, ih, ih, hlength, pack_concat]
    congr 1
    · exact pack_congr _ _ (fun i hi => by
        simpa only [Nat.zero_add] using (lane_window (w := w) (a := x) (start := 0) hi))
    · exact congrArg (fun y => 2^(v*2^d) * y)
        (pack_congr _ _ (fun i hi => lane_window hi))

theorem fits_widenPow2 {w v x d : Nat} (h : w ≤ v) :
    Fits v (2^d) (widenPow2 w v x d) := by
  rw [widenPow2_eq_pack]
  exact pack_fits (fun i _ => (lane_lt w x i).trans_le (Nat.pow_le_pow_right (by decide) h))

theorem lane_widenPow2 {w v x d i : Nat} (h : w ≤ v) (hi : i < 2^d) :
    lane v (widenPow2 w v x d) i = lane w x i := by
  rw [widenPow2_eq_pack]
  exact lane_pack (fun j _ => (lane_lt w x j).trans_le (Nat.pow_le_pow_right (by decide) h)) hi

/-- Repack `2^d` lanes at width `v`, reversing their order. -/
def reversePow2 (w v x : Nat) : Nat → Nat
  | 0 => lane w x 0
  | d+1 =>
    let half := 2^d
    reversePow2 w v (window w half x half) d +
      2^(v*half) * reversePow2 w v (window w half x 0) d

theorem reversePow2_eq_pack (w v x d : Nat) :
    reversePow2 w v x d = pack v (2^d) (fun i => lane w x (2^d-1-i)) := by
  induction d generalizing x with
  | zero => simp [reversePow2, pack]
  | succ d ih =>
    have hlength : 2^(d+1) = 2^d+2^d := by rw [Nat.pow_succ, Nat.mul_two]
    rw [reversePow2, ih, ih, hlength, pack_concat]
    congr 1
    · apply pack_congr
      intro i hi
      rw [lane_window (by omega : 2^d-1-i < 2^d)]
      congr 1
      omega
    · apply congrArg (fun y => 2^(v*2^d) * y)
      apply pack_congr
      intro i hi
      rw [lane_window (by omega : 2^d-1-i < 2^d)]
      congr 1
      omega

theorem fits_reversePow2 {w v x d : Nat} (h : w ≤ v) :
    Fits v (2^d) (reversePow2 w v x d) := by
  rw [reversePow2_eq_pack]
  exact pack_fits (fun i _ => (lane_lt w x _).trans_le (Nat.pow_le_pow_right (by decide) h))

theorem lane_reversePow2 {w v x d i : Nat} (h : w ≤ v) (hi : i < 2^d) :
    lane v (reversePow2 w v x d) i = lane w x (2^d-1-i) := by
  rw [reversePow2_eq_pack]
  exact lane_pack (fun j _ => (lane_lt w x _).trans_le (Nat.pow_le_pow_right (by decide) h)) hi

end Favard.PackedLanes
