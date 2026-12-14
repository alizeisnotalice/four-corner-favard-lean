import Favard.DualRowsBands
import Favard.DualRowsReflect
import Favard.DualRowsSegments
import Favard.PackedDualWeights

/-! Packed finite arithmetic certificates for the spatial second moment. -/
namespace Favard.DualRows
open PackedLanes
set_option maxRecDepth 4000

private def width : ℕ := 160

private theorem limb_lt (a i : ℕ) : limb a i < 2^32 := by
  exact Nat.mod_lt _ (by decide)

private theorem knot_le (r : Template) (hD : 0 < r.D) (x : ℤ) : knot r x ≤ r.D*(2^32) := by
  simp only [knot]
  split
  · exact Nat.zero_le _
  · let y := x.natAbs
    change (r.D - y % r.D) * limb r.ordinates (y/r.D) + y % r.D * limb r.ordinates (y/r.D+1) ≤ _
    have t_le : y%r.D ≤ r.D := (Nat.mod_lt _ hD).le
    apply le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (limb_lt ..).le)
      (Nat.mul_le_mul_left _ (limb_lt ..).le))
    rw [← Nat.add_mul, Nat.sub_add_cancel t_le]

private theorem coeff_le (r : Template) (x : ℤ) : coeffNat r x ≤ 2^128 := by
  have hw : cellWeight r (x/4) ≤ 2^32 := by
    unfold cellWeight
    split
    · exact (limb_lt ..).le
    · decide
  have hr : ratio r x ≤ 2^32 := (limb_lt ..).le
  exact (Nat.mul_le_mul hw (Nat.pow_le_pow_left hr 3)).trans_eq (by decide)

private theorem numerator_le {r : Template} (hD : 0 < r.D) (x : ℤ) : numerator r x ≤ 4*(r.D*2^32) := by
  unfold numerator
  let t := (x%4).toNat
  change (4-t)*knot r (x/4) + t*knot r (x/4+1) ≤ _
  have ht : t ≤ 4 := by dsimp [t]; omega
  apply le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (knot_le r hD _))
    (Nat.mul_le_mul_left _ (knot_le r hD _)))
  rw [← Nat.add_mul, Nat.sub_add_cancel ht]

private theorem minAt_bound {f : ℤ → ℕ} {B : ℕ} (hf : ∀ j, f j ≤ B) (e : ℤ) (n : ℕ) :
    minAt f e n ≤ B := (minAt_le_sample f e (Nat.zero_le n)).trans (by simpa using hf e)
private theorem maxAt_bound {f : ℤ → ℕ} {B : ℕ} (hf : ∀ j, f j ≤ B) (e : ℤ) (n : ℕ) :
    maxAt f e n ≤ B := by
  obtain ⟨k, _, hk⟩ := maxAt_attained f e n
  rw [hk]
  exact hf _

private theorem den_le (r : Template) (hD : 0 < r.D) (e : ℤ) : sum16 (lower r e) ≤ 16*(r.D*2^32) := by
  have hh (d : Digit) : lower r e d ≤ r.D*2^32 := minAt_bound (knot_le r hD) ..
  unfold sum16
  have := hh (0,0); have := hh (0,1); have := hh (0,2); have := hh (0,3)
  have := hh (1,0); have := hh (1,1); have := hh (1,2); have := hh (1,3)
  have := hh (2,0); have := hh (2,1); have := hh (2,2); have := hh (2,3)
  have := hh (3,0); have := hh (3,1); have := hh (3,2); have := hh (3,3)
  omega

private theorem upperSum_le (r : Template) (i : ℤ) : sum16 (upper r i) ≤ 16*2^128 := by
  have hh (d : Digit) : upper r i d ≤ 2^128 := maxAt_bound (coeff_le r) ..
  unfold sum16
  have := hh (0,0); have := hh (0,1); have := hh (0,2); have := hh (0,3)
  have := hh (1,0); have := hh (1,1); have := hh (1,2); have := hh (1,3)
  have := hh (2,0); have := hh (2,1); have := hh (2,2); have := hh (2,3)
  have := hh (3,0); have := hh (3,1); have := hh (3,2); have := hh (3,3)
  omega

/-- Pack the values of `f` over the consecutive indices `e ... e+n-1`. -/
def sample (n : ℕ) (e : ℤ) (f : ℤ → ℕ) : ℕ := pack width n (fun i => f (e+i))

private theorem sample_fits {n : ℕ} {e : ℤ} {f : ℤ → ℕ}
    (hf : ∀ i < n, f (e+i) < 2^width) : Fits width n (sample n e f) := pack_fits hf

private theorem sample_lane {n : ℕ} {e : ℤ} {f : ℤ → ℕ}
    (hf : ∀ i < n, f (e+i) < 2^width) {i : ℕ} (hi : i < n) :
    lane width (sample n e f) i = f (e+i) := lane_pack hf hi

theorem sample_eq {n : ℕ} {e : ℤ} {f : ℤ → ℕ} {x : ℕ}
    (hx : Fits width n x) (h : ∀ i < n, lane width x i = f (e+i)) :
    x = sample n e f := (pack_lanes hx).symm.trans (pack_congr width n h)

def ratioVec (r : Template) (n : ℕ) (e : ℤ) : ℕ :=
  if n ≤ 256 then signedRatioPacket width n r e else sample n e (ratio r)

private theorem ratioVec_eq (r : Template) (n : ℕ) (e : ℤ) :
    ratioVec r n e = sample n e (ratio r) := by
  unfold ratioVec
  split
  · exact signedRatioPacket_eq r e (by decide) (by assumption)
  · rfl

def weightVec (r : Template) (n : ℕ) (e : ℤ) : ℕ :=
  if n ≤ 256 ∧ 0 ≤ e ∧ e.toNat+n ≤ r.R then forwardLimbPacket width n r.weights e.toNat
  else sample n e (cellWeight r)

private theorem weightVec_eq (r : Template) (n : ℕ) (e : ℤ) :
    weightVec r n e = sample n e (cellWeight r) := by
  unfold weightVec
  split
  · next h =>
      have he : (e.toNat:ℤ) = e := Int.toNat_of_nonneg h.2.1
      simpa only [he, sample] using forwardWeightPacket_eq r (by decide : 32 ≤ width) h.1 h.2.2
  · rfl

private theorem sample_mul (n : ℕ) (e : ℤ) {f g : ℤ → ℕ}
    (hf : ∀ t, f t < 2^width) (hg : ∀ t, g t < 2^32)
    (hprod : ∀ t, f t * g t < 2^width) :
    mulBits width n (sample n e f) (sample n e g) 32 = sample n e (fun t => f t * g t) := by
  have hf₀ (i : ℕ) (_ : i < n) := hf (e+i)
  have hg₀ (i : ℕ) (_ : i < n) : g (e+i) < 2^width := (hg (e+i)).trans (by decide)
  have hp (i : ℕ) (hi : i < n) :
      lane width (sample n e f) i * lane width (sample n e g) i < 2^width := by
    rw [sample_lane hf₀ hi, sample_lane hg₀ hi]
    exact hprod _
  have hs := sample_fits hf₀
  have hbits : 32 ≤ width := by decide
  apply sample_eq (fits_mulBits hs hbits hp)
  intro i hi
  rw [lane_mulBits hs hbits hp hi, sample_lane hf₀ hi, sample_lane hg₀ hi,
    Nat.mod_eq_of_lt (hg _)]

def edgeWeightVec (r : Template) (n : ℕ) (e : ℤ) : ℕ :=
  if n ≤ 256 then edgeWeightPacket width n r e
  else sample n e (fun t => cellWeight r (t/4))

private theorem edgeWeightVec_eq (r : Template) (n : ℕ) (e : ℤ) :
    edgeWeightVec r n e = sample n e (fun t => cellWeight r (t/4)) := by
  unfold edgeWeightVec
  split
  · exact edgeWeightPacket_eq r e (by decide) (by assumption)
  · rfl

def coeffVec (r : Template) (n : ℕ) (e : ℤ) : ℕ :=
  let a := ratioVec r n e
  let a2 := mulBits width n a a 32
  let a3 := mulBits width n a2 a 32
  mulBits width n a3 (edgeWeightVec r n e) 32

private theorem coeffVec_eq (r : Template) (n : ℕ) (e : ℤ) :
    coeffVec r n e = sample n e (coeffNat r) := by
  have hr (t : ℤ) : ratio r t < 2^32 := limb_lt ..
  have hw (t : ℤ) : cellWeight r (t/4) < 2^32 := by
    unfold cellWeight
    split
    · exact limb_lt ..
    · decide
  have h2 (t : ℤ) : ratio r t * ratio r t ≤ 2^64 :=
    (Nat.mul_le_mul (hr t).le (hr t).le).trans_eq (by decide)
  have h3 (t : ℤ) : ratio r t * ratio r t * ratio r t ≤ 2^96 :=
    (Nat.mul_le_mul (h2 t) (hr t).le).trans_eq (by decide)
  have h4 (t : ℤ) : ratio r t * ratio r t * ratio r t * cellWeight r (t/4) ≤ 2^128 :=
    (Nat.mul_le_mul (h3 t) (hw t).le).trans_eq (by decide)
  simp only [coeffVec, ratioVec_eq, edgeWeightVec_eq]
  rw [sample_mul n e (fun t => (hr t).trans (by decide)) hr (fun t => (h2 t).trans_lt (by decide)),
    sample_mul n e (fun t => (h2 t).trans_lt (by decide)) hr (fun t => (h3 t).trans_lt (by decide)),
    sample_mul n e (fun t => (h3 t).trans_lt (by decide)) hw (fun t => (h4 t).trans_lt (by decide))]
  apply pack_congr
  intro i _
  simp only [coeffNat, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  ac_rfl

private theorem pack_sumBands (r : Template) (n : ℕ) (f : ℤ → ℤ → ℕ → ℕ) :
    sumBands r (fun lo hi => pack width n (f lo hi)) =
      pack width n (fun i => sumBands r (fun lo hi => f lo hi i)) := by
  simp only [sumBands, pack_scale, pack_add]

private theorem sample_window (n m start : ℕ) (e : ℤ) {v : ℤ → ℕ}
    (hsize : start+n ≤ m) (hv : ∀ j, v j < 2^width) :
    window width n (sample m e v) start = sample n (e+start) v := by
  apply sample_eq (fits_window width n _ _)
  intro i hi
  have h : start+i < m := by omega
  rw [lane_window hi, sample_lane (fun j _ => hv (e+j)) h, Nat.cast_add, add_assoc]

def packMinAt (n : ℕ) (read : ℕ → ℕ) : ℕ → ℕ
  | 0 => read 0
  | k+1 => minVec width n (read (k+1)) (packMinAt n read k)

def packMaxAt (n : ℕ) (read : ℕ → ℕ) : ℕ → ℕ
  | 0 => read 0
  | k+1 => maxVec width n (read (k+1)) (packMaxAt n read k)

private theorem packMinAt_eq (n : ℕ) {v : ℤ → ℕ} {read : ℕ → ℕ} (hv : ∀ i, v i < 2^(width-1))
    (e : ℤ) (k : ℕ) (hr : ∀ j ≤ k, read j = sample n (e+j) v) :
    packMinAt n read k = sample n e (fun j => minAt v j k) := by
  induction k with
  | zero => simpa only [packMinAt, Nat.cast_zero, add_zero, minAt] using hr 0 (Nat.le_refl _)
  | succ k ih =>
    rw [packMinAt, ih (fun j hj => hr j (by omega)), hr _ (Nat.le_refl _), Nat.cast_succ, ← add_assoc e]
    have hw : 0 < width := by decide
    have h₀ : ∀ i : ℕ, i < n → v (e+k+1+i) < 2^width := fun i _ =>
      (hv _).trans (by decide)
    have h₁ : ∀ i : ℕ, i < n → minAt v (e+i) k < 2^width := fun i _ =>
      (minAt_bound (fun j => (hv j).le) _ _).trans_lt (by decide)
    have hf₀ := sample_fits h₀
    have hf₁ := sample_fits (e := e) (f := fun j => minAt v j k) h₁
    apply sample_eq (fits_minVec hf₀ hf₁)
    intro i hi
    rw [lane_minVec hw hf₀ hf₁
      (fun j hj => by rw [sample_lane h₀ hj]; exact hv _)
      (fun j hj => by
        rw [sample_lane (e := e) (f := fun j => minAt v j k) h₁ hj]
        exact (minAt_le_sample v (e+j) (Nat.zero_le k)).trans_lt (hv _)) hi,
      sample_lane h₀ hi, sample_lane (e := e) (f := fun j => minAt v j k) h₁ hi, minAt]
    congr 2; omega

private theorem packMaxAt_eq (n : ℕ) {v : ℤ → ℕ} {read : ℕ → ℕ} (hv : ∀ i, v i < 2^(width-1))
    (e : ℤ) (k : ℕ) (hr : ∀ j ≤ k, read j = sample n (e+j) v) :
    packMaxAt n read k = sample n e (fun j => maxAt v j k) := by
  induction k with
  | zero => simpa only [packMaxAt, Nat.cast_zero, add_zero, maxAt] using hr 0 (Nat.le_refl _)
  | succ k ih =>
    rw [packMaxAt, ih (fun j hj => hr j (by omega)), hr _ (Nat.le_refl _), Nat.cast_succ, ← add_assoc e]
    have hw : 0 < width := by decide
    have hb (j : ℤ) : maxAt v j k < 2^(width-1) := by
      obtain ⟨i, _, hi⟩ := maxAt_attained v j k
      rw [hi]; exact hv _
    have h₀ : ∀ i : ℕ, i < n → v (e+k+1+i) < 2^width := fun i _ =>
      (hv _).trans (by decide)
    have h₁ : ∀ i : ℕ, i < n → maxAt v (e+i) k < 2^width := fun i _ =>
      (hb _).trans (by decide)
    have hf₀ := sample_fits h₀
    have hf₁ := sample_fits (e := e) (f := fun j => maxAt v j k) h₁
    apply sample_eq (fits_maxVec hf₀ hf₁)
    intro i hi
    rw [lane_maxVec hw hf₀ hf₁
      (fun j hj => by rw [sample_lane h₀ hj]; exact hv _)
      (fun j hj => by rw [sample_lane (e := e) (f := fun j => maxAt v j k) h₁ hj]; exact hb _) hi,
      sample_lane h₀ hi, sample_lane (e := e) (f := fun j => maxAt v j k) h₁ hi, maxAt]
    congr 2; omega

def denominatorVec (r : Template) (n : ℕ) (e : ℤ) : ℕ :=
  sumBands r fun lo hi =>
    let k := (hi-lo).toNat
    let v := knotSpanPack width r (n+k) (n+k) (e+lo)
    packMinAt n (window width n v) k

def majorantVec (r : Template) (n : ℕ) (e : ℤ) : ℕ :=
  sumBands r fun lo hi =>
    let k := (hi-lo).toNat
    let v := coeffVec r (n+k) (e-hi)
    packMaxAt n (window width n v) k

private theorem denominatorVec_eq (r : Template) (n : ℕ) (e : ℤ) (hD : 0 < r.D)
    (hD' : r.D ≤ 2^32) (hab : r.A ≤ r.B) :
    denominatorVec r n e = sample n e (fun e => sum16 (lower r e)) := by
  have hv (i : ℤ) : knot r i < 2^(width-1) :=
    (knot_le r hD i).trans_lt ((Nat.mul_le_mul_right _ hD').trans_lt (by decide))
  have hlower (lo : ℤ) (k : ℕ) :
      packMinAt n (window width n (knotSpanPack width r (n+k) (n+k) (e+lo))) k =
        sample n (e+lo) (fun j => minAt (knot r) j k) := by
    apply packMinAt_eq n hv
    intro j hj
    rw [knotSpanPack_eq width r (by decide) hD _ _ _ (Nat.le_refl _)]
    exact sample_window n (n+k) j (e+lo) (by omega) fun t => (hv t).trans (by decide)
  simp only [denominatorVec, hlower, sample]
  rw [pack_sumBands]
  apply pack_congr
  intro i hi
  simp only [fastDen, ← fastDen_correct r _ hab]
  congr 1
  funext lo hi
  rw [show e+lo+(i:ℤ) = e+i+lo by omega]

private theorem majorantVec_eq (r : Template) (n : ℕ) (e : ℤ) (hab : r.A ≤ r.B) :
    majorantVec r n e = sample n e (fun e => sum16 (upper r e)) := by
  have hv (i : ℤ) : coeffNat r i < 2^(width-1) := (coeff_le r i).trans_lt (by decide)
  have hupper (hi : ℤ) (k : ℕ) :
      packMaxAt n (window width n (coeffVec r (n+k) (e-hi))) k =
        sample n (e-hi) (fun j => maxAt (coeffNat r) j k) := by
    apply packMaxAt_eq n hv
    intro j hj
    rw [coeffVec_eq]
    exact sample_window n (n+k) j (e-hi) (by omega) fun t => (hv t).trans (by decide)
  simp only [majorantVec, hupper, sample]
  rw [pack_sumBands]
  apply pack_congr
  intro i hi
  simp only [← fastMajorant_correct r _ hab, fastMajorant]
  congr 1
  funext lo hi
  rw [show e-hi+(i:ℤ) = e+i-hi by omega]
  rfl

private theorem sample_compare {n : ℕ} {e : ℤ} {f g : ℤ → ℕ}
    (hf : ∀ t, f t < 2^(width-1)) (hg : ∀ t, g t < 2^(width-1))
    (h : leAll width n (sample n e f) (sample n e g) = true) {i : ℕ} (hi : i < n) :
    f (e+i) ≤ g (e+i) := by
  have hf₀ (i : ℕ) (_ : i < n) : f (e+i) < 2^width := (hf _).trans (by decide)
  have hg₀ (i : ℕ) (_ : i < n) : g (e+i) < 2^width := (hg _).trans (by decide)
  simpa only [sample_lane hf₀ hi, sample_lane hg₀ hi] using
    leAll_sound (by decide : 0 < width) (sample_fits hf₀) (sample_fits hg₀)
      (fun j hj => by rw [sample_lane hf₀ hj]; exact hf _)
      (fun j hj => by rw [sample_lane hg₀ hj]; exact hg _) h hi

def edgeVec (r : Template) (n : ℕ) (e : ℤ) : Bool :=
  let ratios := ratioVec r n e
  leAll width n (unit * sample n e (numerator r))
    (mulBits width n (denominatorVec r n e) ratios 32) &&
  leAll width n (unit * sample n (e+1) (numerator r))
    (mulBits width n (denominatorVec r n (e+1)) ratios 32)

def cellVec (r : Template) (n : ℕ) (e : ℤ) : Bool :=
  leAll width n (2000 * majorantVec r n e)
    (2309 * 16 * unit^3 * weightVec r n e)

private theorem sample_shift (n : ℕ) (e a : ℤ) (f : ℤ → ℕ) :
    sample n (e+a) f = sample n e (fun t => f (t+a)) := by
  apply pack_congr
  intro i _
  congr 1
  omega

private theorem sample_scale (n : ℕ) (e : ℤ) (c : ℕ) (f : ℤ → ℕ) :
    c * sample n e f = sample n e (fun t => c * f t) := pack_scale ..

theorem edgeVec_sound {r : Template} {n : ℕ} {e : ℤ} (hD : 0 < r.D)
    (hD' : r.D ≤ 2^32) (hab : r.A ≤ r.B) (h : edgeVec r n e = true) {i : ℕ} (hi : i < n) :
    ratioOK r (e+i) = true := by
  have hnum (t : ℤ) : unit * numerator r t < 2^(width-1) :=
    (Nat.mul_le_mul_left _ ((numerator_le hD t).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hD')))).trans_lt (by decide)
  have hr (t : ℤ) : ratio r t < 2^32 := limb_lt ..
  have hd (t : ℤ) : sum16 (lower r t) ≤ 16*2^64 :=
    (den_le r hD t).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hD'))
  have hp (t s : ℤ) : sum16 (lower r t) * ratio r s < 2^(width-1) :=
    (Nat.mul_le_mul (hd t) (hr s).le).trans_lt (by decide)
  have hs (p : ℤ) :
      leAll width n (unit * sample n (e+p) (numerator r))
        (mulBits width n (denominatorVec r n (e+p)) (sample n e (ratio r)) 32) = true →
      unit * numerator r (e+i+p) ≤ sum16 (lower r (e+i+p)) * ratio r (e+i) := by
    rw [denominatorVec_eq r n _ hD hD' hab, sample_shift n e p, sample_shift n e p, sample_scale,
      sample_mul n e (fun t => (hd (t+p)).trans_lt (by decide)) hr
        (fun t => (hp (t+p) t).trans (by decide))]
    exact fun h => sample_compare (fun t => hnum (t+p)) (fun t => hp (t+p) t) h hi
  simp only [edgeVec, ratioVec_eq, Bool.and_eq_true] at h
  obtain ⟨h0,h1⟩ := h
  have l := hs 0 (by simpa only [add_zero] using h0)
  have r' := hs 1 h1
  apply decide_eq_true
  simpa only [add_zero, Nat.mul_comm (sum16 (lower r (e+i))) _,
    Nat.mul_comm (sum16 (lower r (e+i+1))) _] using And.intro l r'

theorem cellVec_sound {r : Template} {n : ℕ} {e : ℤ} (hab : r.A ≤ r.B)
    (h : cellVec r n e = true) {i : ℕ} (hi : i < n) : dualOK r (e+i) = true := by
  have hw (j : ℤ) : cellWeight r j ≤ 2^32 := by
    unfold cellWeight
    split
    · exact (limb_lt ..).le
    · decide
  simp only [cellVec, majorantVec_eq r n e hab, weightVec_eq, sample_scale] at h
  have hh := sample_compare
    (fun t => (Nat.mul_le_mul_left 2000 (upperSum_le r t)).trans_lt (by decide))
    (fun t => (Nat.mul_le_mul_left (2309*16*unit^3) (hw t)).trans_lt (by decide)) h hi
  exact decide_eq_true hh

/-- The vertex majorants require one packed multiplication per spatial vertex.
The edge ratio can be the maximum of the two checked vertex majorants. -/
theorem ratioOK_from_vertices (r : Template) (v : ℤ → ℕ) (e : ℤ)
    (he₀ : unit * numerator r e ≤ v e * sum16 (lower r e))
    (he₁ : unit * numerator r (e+1) ≤ v (e+1) * sum16 (lower r (e+1)))
    (hv : max (v e) (v (e+1)) ≤ ratio r e) : ratioOK r e = true := by
  apply decide_eq_true
  exact ⟨he₀.trans (Nat.mul_le_mul_right _ ((le_max_left ..).trans hv)),
    he₁.trans (Nat.mul_le_mul_right _ ((le_max_right ..).trans hv))⟩

def vertexBound (nodes : ℕ) (e : ℤ) : ℕ := limb nodes e.toNat

def vertexRatiosVec (nodes n : ℕ) (e : ℤ) : ℕ :=
  if n ≤ 256 ∧ 0 ≤ e then forwardLimbPacket width n nodes e.toNat
  else sample n e (vertexBound nodes)

private theorem vertexRatiosVec_eq (nodes n : ℕ) (e : ℤ) :
    vertexRatiosVec nodes n e = sample n e (vertexBound nodes) := by
  unfold vertexRatiosVec
  split
  · next h =>
      rw [forwardLimbPacket_eq (by decide : 32 ≤ width) h.1]
      apply pack_congr
      intro i _
      simp only [vertexBound, show e.toNat+i = (e+(i:ℤ)).toNat by omega]
  · rfl

/-- This checks the closed-vertex inequality exactly once per vertex. -/
def vertexVec (r : Template) (nodes n : ℕ) (e : ℤ) : Bool :=
  leAll width n (unit * sample n e (numerator r))
    (mulBits width n (denominatorVec r n e) (vertexRatiosVec nodes n e) 32)

def edgeBoundVec (r : Template) (nodes n : ℕ) (e : ℤ) : Bool :=
  leAll width n (packMaxAt n (fun i => vertexRatiosVec nodes n (e+i)) 1) (ratioVec r n e)

theorem vertexVec_sound {r : Template} {nodes n : ℕ} {e : ℤ} (hD : 0 < r.D)
    (hD' : r.D ≤ 2^32) (hab : r.A ≤ r.B) (h : vertexVec r nodes n e = true)
    {i : ℕ} (hi : i < n) :
    unit * numerator r (e+i) ≤ vertexBound nodes (e+i) * sum16 (lower r (e+i)) := by
  have hnum (t : ℤ) : unit * numerator r t < 2^(width-1) :=
    (Nat.mul_le_mul_left _ ((numerator_le hD t).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hD')))).trans_lt (by decide)
  have hr (t : ℤ) : vertexBound nodes t < 2^32 := limb_lt ..
  have hd (t : ℤ) : sum16 (lower r t) ≤ 16*2^64 :=
    (den_le r hD t).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hD'))
  have hp (t : ℤ) : sum16 (lower r t) * vertexBound nodes t < 2^(width-1) :=
    (Nat.mul_le_mul (hd t) (hr t).le).trans_lt (by decide)
  rw [vertexVec, vertexRatiosVec_eq, denominatorVec_eq r n e hD hD' hab, sample_scale,
    sample_mul n e (fun t => (hd t).trans_lt (by decide)) hr
      (fun t => (hp t).trans (by decide))] at h
  simpa only [Nat.mul_comm (sum16 (lower r (e+i))) _] using sample_compare hnum hp h hi

theorem edgeBoundVec_sound {r : Template} {nodes n : ℕ} {e : ℤ}
    (h : edgeBoundVec r nodes n e = true) {i : ℕ} (hi : i < n) :
    max (vertexBound nodes (e+i)) (vertexBound nodes (e+i+1)) ≤ ratio r (e+i) := by
  have hv (t : ℤ) : vertexBound nodes t < 2^(width-1) := (limb_lt ..).trans (by decide)
  have hmax := packMaxAt_eq n hv e 1 (fun j _ => vertexRatiosVec_eq nodes n (e+j))
  simp only [edgeBoundVec, ratioVec_eq, hmax, maxAt, Nat.zero_add, Nat.cast_one] at h
  have hm := sample_compare (fun t => max_lt (hv _) (hv _))
      (fun t => (limb_lt r.ratios (edgeAbs t)).trans (by decide)) h hi
  simpa only [max_comm, ratio] using hm

/-- Use packets up to 256 samples, with an exact sized last packet. -/
def checkedPackets (test : ℕ → ℕ → Bool) (total : ℕ) : ℕ → Prop
  | 0 => True
  | k+1 => checkedPackets test total k ∧ test (min 256 (total-256*k)) (256*k) = true

private theorem checkedPackets_at {test : ℕ → ℕ → Bool} {total n : ℕ}
    (h : checkedPackets test total n) {k : ℕ} (hk : k < n) :
    test (min 256 (total-256*k)) (256*k) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt|rfl
    · exact ih h.1 hlt
    · exact h.2

private theorem checkedPackets_cover {test : ℕ → ℕ → Bool} {total : ℕ}
    (h : checkedPackets test total ((total+255)/256)) {i : ℕ} (hi : i < total) :
    ∃ j k : ℕ, i = 256*k+j ∧ j < min 256 (total-256*k) ∧
      test (min 256 (total-256*k)) (256*k) = true := by
  have hsplit := Nat.div_add_mod i 256
  have hmod := Nat.mod_lt i (by decide : 0 < 256)
  exact ⟨i%256, i/256, by omega, by omega, checkedPackets_at h (by omega)⟩

private theorem checkedBlocks_of_forall {f : ℕ → Bool} {n : ℕ}
    (h : ∀ i, i < 32*n → f i = true) : checkedBlocks f n := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih (fun i hi => h i (by omega)), List.all_eq_true.mpr ?_⟩
    intro i hi
    have hlt := List.mem_range.mp hi
    exact h _ (by omega)

theorem checked_packed (r : Template) (hsize : 0 < r.R ∧ r.R%32 = 0)
    (hD : 0 < r.D ∧ r.D ≤ 2^32)
    (hrange : r.R ≤ r.A ∧ r.A < r.B ∧ 2*r.B ≤ 3*r.R)
    (hp : checkedBlocks (posTest r) (r.R/32))
    (he : checkedPackets (fun n e => edgeVec r n e) (4*r.R) ((4*r.R+255)/256))
    (hc : checkedPackets (fun n e => cellVec r n e) r.R ((r.R+255)/256)) : Checked r := by
  refine ⟨hsize,hrange,hp,checkedBlocks_of_forall ?_,checkedBlocks_of_forall ?_⟩
  · intro i hi
    obtain ⟨j,k,rfl,hj,h⟩ := checkedPackets_cover he (show i < 4*r.R by omega)
    have hh := edgeVec_sound hD.1 hD.2 hrange.2.1.le h hj
    simpa only [edgeTest_reflect, Nat.cast_add] using hh
  · intro i hi
    obtain ⟨j,k,rfl,hj,h⟩ := checkedPackets_cover hc (show i < r.R by omega)
    have hh := cellVec_sound hrange.2.1.le h hj
    simpa only [cellTest_reflect, Nat.cast_add] using hh

theorem checked_packed_vertices (r : Template) (nodes : ℕ) (hsize : 0 < r.R ∧ r.R%32 = 0)
    (hD : 0 < r.D ∧ r.D ≤ 2^32)
    (hrange : r.R ≤ r.A ∧ r.A < r.B ∧ 2*r.B ≤ 3*r.R)
    (hp : checkedBlocks (posTest r) (r.R/32))
    (hv : checkedPackets (fun n e => vertexVec r nodes n e) (4*r.R+1) ((4*r.R+256)/256))
    (he : checkedPackets (fun n e => edgeBoundVec r nodes n e) (4*r.R) ((4*r.R+255)/256))
    (hc : checkedPackets (fun n e => cellVec r n e) r.R ((r.R+255)/256)) : Checked r := by
  refine ⟨hsize,hrange,hp,checkedBlocks_of_forall ?_,checkedBlocks_of_forall ?_⟩
  · have hv' (i : ℕ) (hi : i < 4*r.R+1) :
        unit*numerator r i ≤ vertexBound nodes i * sum16 (lower r i) := by
      obtain ⟨j,k,rfl,hj,h⟩ := checkedPackets_cover hv hi
      simpa only [Nat.cast_add] using vertexVec_sound hD.1 hD.2 hrange.2.1.le h hj
    intro i hi
    rw [edgeTest_reflect]
    apply ratioOK_from_vertices r (vertexBound nodes) _ (hv' i (by omega))
      (by simpa only [Nat.cast_succ] using hv' (i+1) (by omega))
    obtain ⟨j,k,rfl,hj,h⟩ := checkedPackets_cover he (show i < 4*r.R by omega)
    simpa only [Nat.cast_add] using edgeBoundVec_sound h hj
  · intro i hi
    obtain ⟨j,k,rfl,hj,h⟩ := checkedPackets_cover hc (show i < r.R by omega)
    have hh := cellVec_sound hrange.2.1.le h hj
    simpa only [cellTest_reflect, Nat.cast_add] using hh

end Favard.DualRows
