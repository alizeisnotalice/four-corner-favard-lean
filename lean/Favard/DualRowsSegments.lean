import Favard.DualRowsData
import Favard.PackedLanesRepack

/-! Packed evaluation within a single affine segment of the interpolant. -/
namespace Favard.DualRows
open PackedLanes

/-- Increasing local indices in a packed packet. This depends only on width and
packet length so its value can be shared across rows. -/
def laneRamp (w n : ℕ) : ℕ := pack w n id

private theorem const_eq_pack {w n c : ℕ} (hw : 0 < w) :
    constant w n c = pack w n (fun _ => c) := by
  rw [constant, ones_eq_pack hw, pack_scale]
  simp only [Nat.mul_one]

def risingPacket (w n D t u v : ℕ) : ℕ :=
  u * (constant w n (D-t) - laneRamp w n) +
  v * (constant w n t + laneRamp w n)

def fallingPacket (w n D t u v : ℕ) : ℕ :=
  u * (constant w n (D-t) + laneRamp w n) +
  v * (constant w n t - laneRamp w n)

theorem risingPacket_eq {w n D t u v : ℕ} (hw : 0 < w) (hb : t+n ≤ D+1) :
    risingPacket w n D t u v = pack w n (fun i => u*(D-(t+i))+v*(t+i)) := by
  simp only [risingPacket, const_eq_pack hw, laneRamp]
  rw [pack_sub _ _ _ _ (fun i hi => by dsimp; omega), pack_add,
    pack_scale, pack_scale, pack_add]
  apply pack_congr
  intro i hi
  dsimp
  rw [show D-t-i = D-(t+i) by omega]

theorem fallingPacket_eq {w n D t u v : ℕ} (hw : 0 < w) (hD : t ≤ D) (hb : n ≤ t+1) :
    fallingPacket w n D t u v = pack w n (fun i => u*(D-(t-i))+v*(t-i)) := by
  simp only [fallingPacket, const_eq_pack hw, laneRamp]
  rw [pack_sub _ _ _ _ (fun i hi => by dsimp; omega), pack_add,
    pack_scale, pack_scale, pack_add]
  apply pack_congr
  intro i hi
  dsimp
  rw [show D-t+i = D-(t-i) by omega]

/-- For a nonnegative packet within support and strictly before the next knot,
use only the two distinct packed source ordinates at its endpoints. -/
def positiveKnotPacket (w n : ℕ) (r : Template) (e : ℕ) : ℕ :=
  let q := e/r.D
  risingPacket w n r.D (e%r.D) (limb r.ordinates q) (limb r.ordinates (q+1))

theorem positiveKnotPacket_eq {w n e : ℕ} {r : Template} (hw : 0 < w) (hD : 0 < r.D)
    (hs : e+n ≤ r.R) (hb : e%r.D+n ≤ r.D) :
    positiveKnotPacket w n r e = pack w n (fun i => knot r ((e:ℤ)+i)) := by
  simp only [positiveKnotPacket, risingPacket_eq hw (hb.trans (Nat.le_succ _))]
  apply pack_congr
  intro i hi
  have he : (e%r.D+i)+r.D*(e/r.D) = e+i := by
    rw [Nat.add_comm (e%r.D) i, Nat.add_assoc, Nat.mod_add_div, Nat.add_comm]
  have ht : e%r.D+i < r.D := by omega
  have hd : (e+i)/r.D = e/r.D := by
    conv_lhs => rw [← he]
    rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt ht, Nat.zero_add]
  have hm : (e+i)%r.D = e%r.D+i := by
    conv_lhs => rw [← he]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  have hR : ¬ r.R ≤ e+i := by omega
  have ha : ((e:ℤ)+i).natAbs = e+i := by omega
  unfold knot
  simp only [ha, hR, ite_false, hd, hm, Nat.mul_comm]

def negativeKnotPacket (w n : ℕ) (r : Template) (e : ℕ) : ℕ :=
  let q := e/r.D
  fallingPacket w n r.D (e%r.D) (limb r.ordinates q) (limb r.ordinates (q+1))

theorem negativeKnotPacket_eq {w n e : ℕ} {r : Template} (hw : 0 < w) (hD : 0 < r.D)
    (hs : e < r.R) (hb : n ≤ e%r.D+1) :
    negativeKnotPacket w n r e = pack w n (fun i => knot r (-(e:ℤ)+i)) := by
  have hmD := Nat.mod_lt e hD
  simp only [negativeKnotPacket, fallingPacket_eq hw hmD.le hb]
  apply pack_congr
  intro i hi
  have hh := Nat.mod_add_div e r.D
  have hle : i ≤ e%r.D := by omega
  have he : (e%r.D-i)+r.D*(e/r.D) = e-i := by omega
  have ht : e%r.D-i < r.D := by omega
  have hd : (e-i)/r.D = e/r.D := by
    conv_lhs => rw [← he]
    rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt ht, Nat.zero_add]
  have hm : (e-i)%r.D = e%r.D-i := by
    conv_lhs => rw [← he]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  have hR : ¬ r.R ≤ e-i := by omega
  have ha : (-(e:ℤ)+i).natAbs = e-i := by omega
  unfold knot
  simp only [ha, hR, ite_false, hd, hm, Nat.mul_comm]

/-- The length and packed values of the first affine or zero piece in a window. -/
def knotSpan (w : ℕ) (r : Template) (n : ℕ) (e : ℤ) : ℕ × ℕ :=
  let s := e.natAbs
  if 0 ≤ e then
    if r.R ≤ s then (n, 0)
    else
      let k := min n (min (r.R-s) (r.D-s%r.D))
      (k, positiveKnotPacket w k r s)
  else
    if r.R ≤ s then (min n (s+1-r.R), 0)
    else
      let k := min n (s%r.D+1)
      (k, negativeKnotPacket w k r s)

private theorem zeroPack (w n : ℕ) : pack w n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pack, ih]

theorem knotSpan_sound (w n : ℕ) (r : Template) (e : ℤ) (hw : 0 < w) (hD : 0 < r.D)
    (hn : 0 < n) :
    let p := knotSpan w r n e
    (0 < p.1 ∧ p.1 ≤ n) ∧ p.2 = pack w p.1 (fun i => knot r (e+i)) := by
  let s := e.natAbs
  have hd := Nat.mod_lt s hD
  by_cases he : 0 ≤ e
  · have he' : (s:ℤ) = e := by omega
    by_cases hR : r.R ≤ s
    · simp only [knotSpan, he, ite_true, show r.R ≤ e.natAbs from hR]
      refine ⟨⟨hn, le_rfl⟩, ?_⟩
      rw [← zeroPack w n]
      apply pack_congr
      intro i hi
      have h : r.R ≤ (e+(i:ℤ)).natAbs := by omega
      simp [knot, h]
    · simp only [knotSpan, he, ite_true, show ¬r.R ≤ e.natAbs from hR, ite_false]
      change (0 < min n (min (r.R-s) (r.D-s%r.D)) ∧ min n (min (r.R-s) (r.D-s%r.D)) ≤ n) ∧ _
      refine ⟨⟨by omega, min_le_left ..⟩, ?_⟩
      let k := min n (min (r.R-s) (r.D-s%r.D))
      have h₁ : s+k ≤ r.R := by dsimp [k]; omega
      have h₂ : s%r.D+k ≤ r.D := by dsimp [k]; omega
      simpa only [he'] using positiveKnotPacket_eq (e := s) hw hD h₁ h₂
  · have he' : -(s:ℤ) = e := by omega
    by_cases hR : r.R ≤ s
    · simp only [knotSpan, he, ite_false, show r.R ≤ e.natAbs from hR, ite_true]
      change (0 < min n (s+1-r.R) ∧ min n (s+1-r.R) ≤ n) ∧ _
      refine ⟨⟨by omega, min_le_left ..⟩, ?_⟩
      rw [← zeroPack w (min n (s+1-r.R))]
      apply pack_congr
      intro i hi
      have h : r.R ≤ (e+(i:ℤ)).natAbs := by omega
      simp [knot, h]
    · simp only [knotSpan, he, ite_false, show ¬r.R ≤ e.natAbs from hR]
      change (0 < min n (s%r.D+1) ∧ min n (s%r.D+1) ≤ n) ∧ _
      refine ⟨⟨by omega,min_le_left ..⟩, ?_⟩
      let k := min n (s%r.D+1)
      have h₁ : s < r.R := by omega
      have h₂ : k ≤ s%r.D+1 := min_le_right ..
      simpa only [he'] using negativeKnotPacket_eq (e := s) hw hD h₁ h₂

/-- Read consecutive affine segments, decreasing the available fuel even for
an invalid candidate whose coarse spacing is zero. -/
def knotSpanPack (w : ℕ) (r : Template) : ℕ → ℕ → ℤ → ℕ
  | 0, _, _ => 0
  | fuel+1, n, e =>
    if n = 0 then 0 else
      let (k,v) := knotSpan w r n e
      v + 2^(w*k) * knotSpanPack w r fuel (n-k) (e+k)

theorem knotSpanPack_eq (w : ℕ) (r : Template) (hw : 0 < w) (hD : 0 < r.D)
    (fuel n : ℕ) (e : ℤ) (hf : n ≤ fuel) :
    knotSpanPack w r fuel n e = pack w n (fun i => knot r (e+i)) := by
  induction fuel generalizing n e with
  | zero => simp [show n = 0 by omega, knotSpanPack, pack]
  | succ fuel ih =>
    by_cases hn : n = 0
    · simp [hn, knotSpanPack, pack]
    · have h := knotSpan_sound w n r e hw hD (Nat.pos_of_ne_zero hn)
      let k := (knotSpan w r n e).1
      have hpos : 0 < k := h.1.1
      have hk : k ≤ n := h.1.2
      have hv : (knotSpan w r n e).2 = pack w k (fun i => knot r (e+i)) := h.2
      have ht := ih (n-k) (e+k) (by omega)
      simp only [knotSpanPack, hn, ite_false]
      change (knotSpan w r n e).2 + 2^(w*k) * knotSpanPack w r fuel (n-k) (e+k) = _
      rw [ht, hv]
      conv_rhs => rw [← Nat.add_sub_of_le hk, pack_concat]
      congr 2
      apply pack_congr
      intro i _
      simp [add_assoc]

end Favard.DualRows
