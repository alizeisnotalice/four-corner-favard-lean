import Favard.BalancedEndpointInverseBands
import Favard.BalancedEndpointInverseReflect
import Favard.PackedLanes
import Favard.DualRowsSegments
import Favard.PackedLanesRepack
import Favard.BalancedEndpointInverseChunkPackets
import Favard.BalancedEndpointInverseUnitMesh

/-! Packed finite arithmetic certificates for the spatial fifth inverse moment. -/
namespace Favard.BalancedEndpointInverse
open PackedLanes
set_option maxRecDepth 4000


private def width : ℕ := 256

private theorem limb_lt (a i : ℕ) : limb a i < 2^32 := by
  exact Nat.mod_lt _ (by decide)

private theorem chunkLimb_lt (a : ℕ → ℕ) (i : ℕ) : chunkLimb a i < 2^32 :=
  limb_lt _ _

private theorem knot_le (r : Template) (hD : 0 < r.D) (x : ℤ) : knot r x ≤ r.D*(2^32) := by
  unfold knot
  dsimp only
  split
  · exact Nat.zero_le _
  · let y := x.natAbs
    change (r.D - y % r.D) * limb r.ordinates (y/r.D) + y % r.D * limb r.ordinates (y/r.D+1) ≤ _
    have t_le : y%r.D ≤ r.D := (Nat.mod_lt _ hD).le
    apply le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (limb_lt ..).le)
      (Nat.mul_le_mul_left _ (limb_lt ..).le))
    rw [← Nat.add_mul, Nat.sub_add_cancel t_le]

private theorem coeff_le (r : Template) (x : ℤ) : coeffNat r x ≤ 2^224 := by
  have hw : cellWeight r (x/4) ≤ 2^32 := by
    unfold cellWeight
    split
    · exact (chunkLimb_lt ..).le
    · decide
  have hr : ratio r x ≤ 2^32 := (chunkLimb_lt ..).le
  exact (Nat.mul_le_mul hw (Nat.pow_le_pow_left hr 6)).trans_eq (by decide)

private theorem numerator_le {r : Template} (hD : 0 < r.D) (x : ℤ) : numerator r x ≤ 4*(r.D*2^32) := by
  unfold numerator
  let t := (x%4).toNat
  change (4-t)*knot r (x/4) + t*knot r (x/4+1) ≤ _
  have ht : t ≤ 4 := by dsimp [t]; omega
  apply le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (knot_le r hD _))
    (Nat.mul_le_mul_left _ (knot_le r hD _)))
  rw [← Nat.add_mul, Nat.sub_add_cancel ht]

private theorem minAt_bound {f : ℤ → ℕ} {B : ℕ} (hf : ∀ j, f j ≤ B) (e : ℤ) (n : ℕ) :
    minAt f e n ≤ B := (intMinAt_le f e (Nat.zero_le n)).trans (by simpa using hf e)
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

private theorem upperSum_le (r : Template) (i : ℤ) : sum16 (upper r i) ≤ 16*2^224 := by
  have hh (d : Digit) : upper r i d ≤ 2^224 := maxAt_bound (coeff_le r) ..
  unfold sum16
  have := hh (0,0); have := hh (0,1); have := hh (0,2); have := hh (0,3)
  have := hh (1,0); have := hh (1,1); have := hh (1,2); have := hh (1,3)
  have := hh (2,0); have := hh (2,1); have := hh (2,2); have := hh (2,3)
  have := hh (3,0); have := hh (3,1); have := hh (3,2); have := hh (3,3)
  omega

/-- Pack the values of `f` over the consecutive indices `e ... e+n-1`. -/
def sample (n : ℕ) (e : ℤ) (f : ℤ → ℕ) : ℕ := pack width n (fun i => f (e+i))

/-- Balanced construction of a packet, with the signed index passed directly
to each leaf of the recursion. -/
private def sampleTree (f : ℤ → ℕ) : ℕ → ℕ → ℤ → ℕ
  | 0, _, _ => 0
  | fuel+1, n, e =>
    if n = 0 then 0
    else if n = 1 then f e
    else
      let m := n/2
      sampleTree f fuel m e + 2^(width*m) * sampleTree f fuel (n-m) (e+m)

private theorem sampleTree_eq (f : ℤ → ℕ) (fuel n : ℕ) (e : ℤ) (h : n ≤ fuel) :
    sampleTree f fuel n e = sample n e f := by
  induction fuel generalizing n e with
  | zero =>
    have hn : n = 0 := by omega
    simp [hn, sampleTree, sample, pack]
  | succ fuel ih =>
    by_cases hn : n = 0
    · simp [hn, sampleTree, sample, pack]
    by_cases h1 : n = 1
    · simp [h1, sampleTree, sample, pack]
    let m := n/2
    have hm : m ≤ n := by dsimp [m]; omega
    have hm' : m ≤ fuel := by dsimp [m]; omega
    have hnm : n-m ≤ fuel := by dsimp [m]; omega
    simp only [sampleTree, hn, h1, ite_false]
    change sampleTree f fuel m e + 2^(width*m) * sampleTree f fuel (n-m) (e+m) = _
    rw [ih m e hm', ih (n-m) (e+m) hnm]
    unfold sample
    conv_rhs => rw [← Nat.add_sub_of_le hm, pack_concat]
    congr 2
    apply pack_congr
    intro i _
    simp only [Nat.cast_add, add_assoc]

private def sampleFast (n : ℕ) (e : ℤ) (f : ℤ → ℕ) :=
  sampleTree f n n e

private theorem sampleFast_eq (n : ℕ) (e : ℤ) (f : ℤ → ℕ) :
    sampleFast n e f = sample n e f :=
  sampleTree_eq f n n e le_rfl

private theorem sample_fits {n : ℕ} {e : ℤ} {f : ℤ → ℕ}
    (hf : ∀ i < n, f (e+i) < 2^width) : Fits width n (sample n e f) := pack_fits hf

private theorem sample_lane {n : ℕ} {e : ℤ} {f : ℤ → ℕ}
    (hf : ∀ i < n, f (e+i) < 2^width) {i : ℕ} (hi : i < n) :
    lane width (sample n e f) i = f (e+i) := lane_pack hf hi

theorem sample_eq {n : ℕ} {e : ℤ} {f : ℤ → ℕ} {x : ℕ}
    (hx : Fits width n x) (h : ∀ i < n, lane width x i = f (e+i)) :
    x = sample n e f := (pack_lanes hx).symm.trans (pack_congr width n h)

private theorem pack_sumBands (r : Template) (n : ℕ) (f : ℤ → ℤ → ℕ → ℕ) :
    sumBands r (fun lo hi => pack width n (f lo hi)) =
      pack width n (fun i => sumBands r (fun lo hi => f lo hi i)) := by
  simp only [sumBands, pack_scale, pack_add]

def packMinAt (n : ℕ) (v : ℤ → ℕ) (e : ℤ) : ℕ → ℕ
  | 0 => sample n e v
  | k+1 => minVec width n (sample n (e+k+1) v) (packMinAt n v e k)

def packMaxAt (n : ℕ) (v : ℤ → ℕ) (e : ℤ) : ℕ → ℕ
  | 0 => sample n e v
  | k+1 => maxVec width n (sample n (e+k+1) v) (packMaxAt n v e k)

/-- Reuse the same padded source packet for the whole integer band. -/
def minWindows (n : ℕ) (src : ℕ) : ℕ → ℕ
  | 0 => window width n src 0
  | k+1 => minVec width n (window width n src (k+1)) (minWindows n src k)

def maxWindows (n : ℕ) (src : ℕ) : ℕ → ℕ
  | 0 => window width n src 0
  | k+1 => maxVec width n (window width n src (k+1)) (maxWindows n src k)

private theorem sample_window (n m k : ℕ) (e : ℤ) (v : ℤ → ℕ)
    (hv : ∀ i, v i < 2^width) (hk : k ≤ m) :
    window width n (sample (n+m) e v) k = sample n (e+k) v := by
  apply sample_eq (fits_window ..)
  intro i hi
  rw [lane_window hi, sample_lane (fun j _ => hv (e+j)) (by omega : k+i < n+m)]
  congr 1
  omega

private theorem packMinAt_eq (n : ℕ) {v : ℤ → ℕ} (hv : ∀ i, v i < 2^(width-1))
    (e : ℤ) (k : ℕ) : packMinAt n v e k = sample n e (fun j => minAt v j k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [packMinAt, ih]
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
        rw [sample_lane h₁ hj]
        exact (intMinAt_le v (e+j) (Nat.zero_le k)).trans_lt (hv _)) hi,
      sample_lane h₀ hi, sample_lane h₁ hi, minAt]
    congr 2 <;> omega

private theorem packMaxAt_eq (n : ℕ) {v : ℤ → ℕ} (hv : ∀ i, v i < 2^(width-1))
    (e : ℤ) (k : ℕ) : packMaxAt n v e k = sample n e (fun j => maxAt v j k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [packMaxAt, ih]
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
      (fun j hj => by rw [sample_lane h₁ hj]; exact hb _) hi,
      sample_lane h₀ hi, sample_lane h₁ hi, maxAt]
    congr 2 <;> omega

private theorem minWindows_eq_packMinAt (n m k : ℕ) (e : ℤ) (v : ℤ → ℕ)
    (hv : ∀ i, v i < 2^width) (hk : k ≤ m) :
    minWindows n (sample (n+m) e v) k = packMinAt n v e k := by
  induction k with
  | zero => simpa [minWindows, packMinAt] using sample_window n m 0 e v hv (Nat.zero_le _)
  | succ k ih =>
    rw [minWindows, packMinAt, sample_window n m (k+1) e v hv hk,
      ih (Nat.le_of_succ_le hk)]
    congr 2
    push_cast
    ring

private theorem maxWindows_eq_packMaxAt (n m k : ℕ) (e : ℤ) (v : ℤ → ℕ)
    (hv : ∀ i, v i < 2^width) (hk : k ≤ m) :
    maxWindows n (sample (n+m) e v) k = packMaxAt n v e k := by
  induction k with
  | zero => simpa [maxWindows, packMaxAt] using sample_window n m 0 e v hv (Nat.zero_le _)
  | succ k ih =>
    rw [maxWindows, packMaxAt, sample_window n m (k+1) e v hv hk,
      ih (Nat.le_of_succ_le hk)]
    congr 2
    push_cast
    ring

/-- The affine packet evaluator only uses the spline fields of a dual row. -/
private def splineRow (r : Template) : DualRows.Template :=
  ⟨r.R, r.D, r.A, r.B, r.ordinates, 0, 0⟩

private theorem knotSpan_eq (r : Template) (n : ℕ) (e : ℤ) (hD : 0 < r.D) :
    DualRows.knotSpanPack width (splineRow r) n n e = sample n e (knot r) :=
  DualRows.knotSpanPack_eq width (splineRow r) (by decide) hD n n e le_rfl

def denominatorVec (r : Template) (n : ℕ) (e : ℤ) : ℕ :=
  sumBands r (fun lo hi =>
    let k := (hi-lo).toNat
    minWindows n (DualRows.knotSpanPack width (splineRow r) (n+k) (n+k) (e+lo)) k)

def majorantVec (r : Template) (n : ℕ) (e : ℤ) : ℕ :=
  sumBands r (fun lo hi =>
    let k := (hi-lo).toNat
    maxWindows n (sampleFast (n+k) (e-hi) (coeffNat r)) k)

private theorem denominatorVec_eq (r : Template) (n : ℕ) (e : ℤ) (hD : 0 < r.D)
    (hD' : r.D ≤ 2^32) (hab : r.A ≤ r.B) :
    denominatorVec r n e = sample n e (fun e => sum16 (lower r e)) := by
  have hv (i : ℤ) : knot r i < 2^(width-1) :=
    (knot_le r hD i).trans_lt ((Nat.mul_le_mul_right _ hD').trans_lt (by decide))
  have he (lo hi : ℤ) :
      minWindows n (sample (n+(hi-lo).toNat) (e+lo) (knot r)) (hi-lo).toNat =
        sample n (e+lo) (fun j => minAt (knot r) j (hi-lo).toNat) :=
    (minWindows_eq_packMinAt n _ _ _ _ (fun i => (hv i).trans (by decide)) le_rfl).trans
      (packMinAt_eq n hv _ _)
  simp only [denominatorVec, knotSpan_eq r _ _ hD, he]
  simp only [sample]
  rw [pack_sumBands]
  apply pack_congr
  intro i hi
  simp only [fastDen, ← fastDen_correct r _ hab]
  congr 1
  funext lo hi
  rw [show e+lo+(i:ℤ) = e+(i:ℤ)+lo by omega]

private theorem majorantVec_eq (r : Template) (n : ℕ) (e : ℤ) (hab : r.A ≤ r.B) :
    majorantVec r n e = sample n e (fun e => sum16 (upper r e)) := by
  have hv (i : ℤ) : coeffNat r i < 2^(width-1) := (coeff_le r i).trans_lt (by decide)
  have he (lo hi : ℤ) :
      maxWindows n (sample (n+(hi-lo).toNat) (e-hi) (coeffNat r)) (hi-lo).toNat =
        sample n (e-hi) (fun j => maxAt (coeffNat r) j (hi-lo).toNat) :=
    (maxWindows_eq_packMaxAt n _ _ _ _ (fun i => (hv i).trans (by decide)) le_rfl).trans
      (packMaxAt_eq n hv _ _)
  simp only [majorantVec, sampleFast_eq, he]
  simp only [sample]
  rw [pack_sumBands]
  apply pack_congr
  intro i hi
  simp only [← fastMajorant_correct r _ hab, fastMajorant]
  congr 1
  funext lo hi
  rw [show e-hi+(i:ℤ) = e+(i:ℤ)-hi by omega]
  rfl

private theorem sample_slice (m n : ℕ) (e : ℤ) (k : ℕ) {f : ℤ → ℕ}
    (hf : ∀ j, f j < 2^width) (h : k+n ≤ m) :
    window width n (sample m e f) k = sample n (e+k) f := by
  apply sample_eq (fits_window width n _ _)
  intro i hi
  rw [lane_window hi, sample_lane (fun j _ => hf (e+j)) (by omega : k+i < m)]
  push_cast
  rw [add_assoc]

/-- A previously evaluated packet can be sliced when it covers the requested range. -/
private def reusePacket (anchor : ℤ) (span packet : ℕ) (start : ℤ) (len fallback : ℕ) : ℕ :=
  if anchor ≤ start ∧ (start-anchor).toNat+len ≤ span then
    window width len packet (start-anchor).toNat
  else fallback

private theorem reusePacket_eq (anchor : ℤ) (span : ℕ) (start : ℤ) (len : ℕ)
    {f : ℤ → ℕ} (hf : ∀ e, f e < 2^width) :
    reusePacket anchor span (sampleFast span anchor f) start len (sampleFast len start f) =
      sampleFast len start f := by
  unfold reusePacket
  split
  · next h =>
    rw [sampleFast_eq, sampleFast_eq, sample_slice _ _ _ _ hf h.2]
    congr 2
    omega
  · rfl

/-- The three groups of nearby digit shifts share source windows. More
separated shifts read their own packet. -/
private def gatheredBands (r : Template) (n : ℕ) (e : ℤ) (read : ℕ → ℤ → ℕ)
    (index : ℤ → ℤ → ℤ) (fold : ℕ → ℕ → ℕ) : ℕ :=
  let h := 3*(r.R:ℤ)-2*(r.A:ℤ)
  if h < 0 ∨ 64 < h then
    sumBands r fun lo hi =>
      let k := (hi-lo).toNat
      fold (read (n+k) (index lo hi)) k
  else
    let span := n+h.toNat
    let centerSpan := n+2*h.toNat
    let left := e+(r.A:ℤ)-3*(r.R:ℤ)
    let middle := e-h
    let right := e+(r.A:ℤ)
    let leftPacket := read span left
    let centerPacket := read centerSpan middle
    let rightPacket := read span right
    sumBands r fun lo hi =>
      let k := (hi-lo).toNat
      let pos := index lo hi
      let len := n+k
      fold (reusePacket left span leftPacket pos len
        (reusePacket middle centerSpan centerPacket pos len
          (reusePacket right span rightPacket pos len (read len pos)))) k

private theorem gatheredBands_eq (r : Template) (n : ℕ) (e : ℤ) (read : ℕ → ℤ → ℕ)
    (index : ℤ → ℤ → ℤ) (fold : ℕ → ℕ → ℕ) {f : ℤ → ℕ}
    (hf : ∀ j, f j < 2^width) (hread : ∀ m j, read m j = sampleFast m j f) :
    gatheredBands r n e read index fold =
      sumBands r (fun lo hi => fold (read (n+(hi-lo).toNat) (index lo hi)) (hi-lo).toNat) := by
  dsimp only [gatheredBands]
  split
  · rfl
  · simp only [hread, reusePacket_eq _ _ _ _ hf]

private def majorantVecGathered (r : Template) (n : ℕ) (e : ℤ) : ℕ :=
  gatheredBands r n e (fun m j => sampleFast m j (coeffNat r))
    (fun _ hi => e-hi) (maxWindows n)

private theorem majorantVecGathered_eq (r : Template) (n : ℕ) (e : ℤ) :
    majorantVecGathered r n e = majorantVec r n e := by
  have hf (j : ℤ) : coeffNat r j < 2^width := (coeff_le r j).trans_lt (by decide)
  exact gatheredBands_eq r n e _ _ _ hf (fun _ _ => rfl)

private def denominatorVecGathered (r : Template) (n : ℕ) (e : ℤ) : ℕ :=
  gatheredBands r n e (fun m j => DualRows.knotSpanPack width (splineRow r) m m j)
    (fun lo _ => e+lo) (minWindows n)

private theorem denominatorVecGathered_eq (r : Template) (n : ℕ) (e : ℤ)
    (hD : 0 < r.D) (hD' : r.D ≤ 2^32) :
    denominatorVecGathered r n e = denominatorVec r n e := by
  have hf (j : ℤ) : knot r j < 2^width :=
    (knot_le r hD j).trans_lt ((Nat.mul_le_mul_right _ hD').trans_lt (by decide))
  exact gatheredBands_eq r n e _ _ _ hf fun m j =>
    (knotSpan_eq r m j hD).trans (sampleFast_eq m j _).symm

private def denominatorVecUnit (r : Template) (n : ℕ) (e : ℤ) : ℕ :=
  gatheredBands r n e (unitKnotWindow r) (fun lo _ => e+lo) (minWindows n)

private theorem denominatorVecUnit_eq (r : Template) (n : ℕ) (e : ℤ)
    (hD : 0 < r.D) (hD' : r.D ≤ 2^32) :
    denominatorVecUnit r n e = denominatorVecGathered r n e := by
  have hf (j : ℤ) : knot r j < 2^width :=
    (knot_le r hD j).trans_lt ((Nat.mul_le_mul_right _ hD').trans_lt (by decide))
  unfold denominatorVecUnit denominatorVecGathered
  rw [gatheredBands_eq r n e _ _ _ hf (fun m j =>
      (unitKnotWindow_eq r m j hD).trans (sampleFast_eq m j _).symm),
    gatheredBands_eq r n e _ _ _ hf (fun m j =>
      (knotSpan_eq r m j hD).trans (sampleFast_eq m j _).symm)]
  simp only [unitKnotWindow_eq r _ _ hD, knotSpan_eq r _ _ hD, sample]
  rfl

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

private def packedPowers (n x : ℕ) : ℕ → ℕ
  | 0 => constant width n 1
  | k+1 => mulBits width n (packedPowers n x k) x 32

private theorem ratioPow_fits (r : Template) (j : ℤ) {k : ℕ} (hk : k ≤ 6) :
    ratio r j ^ k < 2^width := by
  calc
    ratio r j ^ k ≤ (2^32)^k := Nat.pow_le_pow_left (chunkLimb_lt ..).le _
    _ = 2^(32*k) := (Nat.pow_mul 2 32 k).symm
    _ ≤ 2^192 := Nat.pow_le_pow_right (by decide) (by omega)
    _ < 2^width := by decide

private theorem packedPowers_eq (r : Template) (n : ℕ) (e : ℤ) (k : ℕ) (hk : k ≤ 6) :
    packedPowers n (sample n e (ratio r)) k = sample n e (fun j => ratio r j ^ k) := by
  induction k with
  | zero =>
    simp only [packedPowers, constant, Nat.one_mul, Nat.pow_zero, sample]
    exact ones_eq_pack (by decide) n
  | succ k ih =>
    rw [packedPowers, ih (by omega),
      sample_mul n e (f := fun j => ratio r j ^ k) (g := ratio r)
        (fun j => ratioPow_fits r j (k := k) (by omega)) (fun _ => chunkLimb_lt ..)
        (fun j => by rw [← Nat.pow_succ]; exact ratioPow_fits r j hk)]
    simp only [Nat.pow_succ]

/-- Read wide packets before multiplying lanes. The fallback handles packets
larger than the three source chunks. -/
private def chunkedCoeff (r : Template) (n : ℕ) (e : ℤ) : ℕ :=
  if n ≤ 512 then
    mulBits width n (packedPowers n (signedChunkPacket width n r.ratios e) 6)
      (edgeWeightPacket width n r e) 32
  else sampleFast n e (coeffNat r)

private theorem chunkedCoeff_eq (r : Template) (n : ℕ) (e : ℤ) :
    chunkedCoeff r n e = sampleFast n e (coeffNat r) := by
  unfold chunkedCoeff
  split
  · next hn =>
    rw [sampleFast_eq, signedChunkPacket_eq _ _ (by decide) hn,
      edgeWeightPacket_eq _ _ (by decide) hn]
    change mulBits _ _ (packedPowers n (sample n e (ratio r)) 6)
      (sample n e (fun j => cellWeight r (j/4))) 32 = _
    have hw (j : ℤ) : cellWeight r (j/4) < 2^32 := by
      unfold cellWeight
      split
      · exact chunkLimb_lt ..
      · decide
    rw [packedPowers_eq r n e 6 (by decide),
      sample_mul n e (fun j => ratioPow_fits r j (by decide)) hw
        (fun j => by rw [Nat.mul_comm]; exact (coeff_le r j).trans_lt (by decide))]
    apply pack_congr
    intro j _
    rw [coeffNat, Nat.mul_comm]
  · rfl

private def majorantVecChunked (r : Template) (n : ℕ) (e : ℤ) : ℕ :=
  gatheredBands r n e (chunkedCoeff r) (fun _ hi => e-hi) (maxWindows n)

private theorem majorantVecChunked_eq (r : Template) (n : ℕ) (e : ℤ) :
    majorantVecChunked r n e = majorantVecGathered r n e := by
  simp only [majorantVecChunked, majorantVecGathered, funext (fun m =>
    funext (chunkedCoeff_eq r m))]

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
  let ratios := sampleFast n e (ratio r)
  leAll width n (unit * sampleFast n e (numerator r))
    (mulBits width n (denominatorVec r n e) ratios 32) &&
  leAll width n (unit * sampleFast n (e+1) (numerator r))
    (mulBits width n (denominatorVec r n (e+1)) ratios 32)

/-- Both endpoint comparisons reuse one additional lane in the spline packets. -/
def edgeVecFast (r : Template) (n : ℕ) (e : ℤ) : Bool :=
  let ratios := sampleFast n e (ratio r)
  let num := sampleFast (n+1) e (numerator r)
  let den := denominatorVec r (n+1) e
  leAll width n (unit * window width n num 0)
    (mulBits width n (window width n den 0) ratios 32) &&
  leAll width n (unit * window width n num 1)
    (mulBits width n (window width n den 1) ratios 32)

private theorem edgeVecFast_eq (r : Template) (n : ℕ) (e : ℤ)
    (hD : 0 < r.D) (hD' : r.D ≤ 2^32) (hab : r.A ≤ r.B) :
    edgeVecFast r n e = edgeVec r n e := by
  have hn (j : ℤ) : numerator r j < 2^width :=
    ((numerator_le hD j).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hD'))).trans_lt (by decide)
  have hd (j : ℤ) : sum16 (lower r j) < 2^width :=
    ((den_le r hD j).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hD'))).trans_lt (by decide)
  simp only [edgeVecFast, edgeVec, sampleFast_eq, denominatorVec_eq r _ _ hD hD' hab]
  rw [sample_window n 1 0 e _ hn (by decide), sample_window n 1 1 e _ hn (by decide),
    sample_window n 1 0 e _ hd (by decide), sample_window n 1 1 e _ hd (by decide)]
  simp only [Nat.cast_zero, Nat.cast_one, add_zero]


def edgeVecGathered (r : Template) (n : ℕ) (e : ℤ) : Bool :=
  let ratios := sampleFast n e (ratio r)
  let num := sampleFast (n+1) e (numerator r)
  let den := denominatorVecGathered r (n+1) e
  leAll width n (unit * window width n num 0)
    (mulBits width n (window width n den 0) ratios 32) &&
  leAll width n (unit * window width n num 1)
    (mulBits width n (window width n den 1) ratios 32)

private theorem edgeVecGathered_eq (r : Template) (n : ℕ) (e : ℤ)
    (hD : 0 < r.D) (hD' : r.D ≤ 2^32) :
    edgeVecGathered r n e = edgeVecFast r n e := by
  rw [edgeVecGathered, edgeVecFast, denominatorVecGathered_eq r _ _ hD hD']


def edgeVecUnit (r : Template) (n : ℕ) (e : ℤ) : Bool :=
  let ratios := sampleFast n e (ratio r)
  let num := sampleFast (n+1) e (numerator r)
  let den := denominatorVecUnit r (n+1) e
  leAll width n (unit * window width n num 0)
    (mulBits width n (window width n den 0) ratios 32) &&
  leAll width n (unit * window width n num 1)
    (mulBits width n (window width n den 1) ratios 32)

private theorem edgeVecUnit_eq (r : Template) (n : ℕ) (e : ℤ)
    (hD : 0 < r.D) (hD' : r.D ≤ 2^32) :
    edgeVecUnit r n e = edgeVecGathered r n e := by
  rw [edgeVecUnit, edgeVecGathered, denominatorVecUnit_eq r _ _ hD hD']


def cellVec (r : Template) (n : ℕ) (e : ℤ) (num : ℕ := 23) (den : ℕ := 10) : Bool :=
  leAll width n (den * majorantVec r n e)
    (num * 16 * unit^6 * sampleFast n e (cellWeight r))

def cellVecGathered (r : Template) (n : ℕ) (e : ℤ) (num den : ℕ) : Bool :=
  leAll width n (den * majorantVecGathered r n e)
    (num * 16 * unit^6 * sampleFast n e (cellWeight r))

private theorem cellVecGathered_eq (r : Template) (n : ℕ) (e : ℤ) (num den : ℕ) :
    cellVecGathered r n e num den = cellVec r n e num den := by
  rw [cellVecGathered, cellVec, majorantVecGathered_eq]

def cellVecChunked (r : Template) (n : ℕ) (e : ℤ) (num den : ℕ) : Bool :=
  leAll width n (den * majorantVecChunked r n e)
    (num * 16 * unit^6 * sampleFast n e (cellWeight r))

private theorem cellVecChunked_eq (r : Template) (n : ℕ) (e : ℤ) (num den : ℕ) :
    cellVecChunked r n e num den = cellVecGathered r n e num den := by
  rw [cellVecChunked, cellVecGathered, majorantVecChunked_eq]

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
  have hr (t : ℤ) : ratio r t < 2^32 := chunkLimb_lt ..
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
  simp only [edgeVec, sampleFast_eq, Bool.and_eq_true] at h
  have ⟨h0,h1⟩ := h
  have l := hs 0 (by simpa only [add_zero] using h0)
  have r' := hs 1 h1
  apply decide_eq_true
  simpa only [add_zero, Nat.mul_comm (sum16 (lower r (e+i))) _,
    Nat.mul_comm (sum16 (lower r (e+i+1))) _] using And.intro l r'

theorem cellVec_soundAt {r : Template} {n : ℕ} {e : ℤ} {num den : ℕ}
    (hnum : num ≤ 400000) (hden : den ≤ 100000) (hab : r.A ≤ r.B)
    (h : cellVec r n e num den = true) {i : ℕ} (hi : i < n) :
    dualOK r (e+i) num den = true := by
  have hw (j : ℤ) : cellWeight r j ≤ 2^32 := by
    unfold cellWeight
    split
    · exact (chunkLimb_lt ..).le
    · decide
  simp only [cellVec, sampleFast_eq, majorantVec_eq r n e hab, sample_scale] at h
  have hl (t : ℤ) : den * sum16 (upper r t) ≤ 100000 * (16*2^224) :=
    Nat.mul_le_mul hden (upperSum_le r t)
  have hr (t : ℤ) : num*16*unit^6*cellWeight r t ≤ 400000*16*unit^6*2^32 :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hnum)) (hw t)
  exact decide_eq_true (sample_compare (fun t => (hl t).trans_lt (by decide))
    (fun t => (hr t).trans_lt (by decide)) h hi)

theorem cellVec_sound {r : Template} {n : ℕ} {e : ℤ} (hab : r.A ≤ r.B)
    (h : cellVec r n e = true) {i : ℕ} (hi : i < n) : dualOK r (e+i) = true :=
  cellVec_soundAt (by decide) (by decide) hab h hi

/-- The packed tests cover consecutive nonnegative blocks. Reflection gives
the two signed checks required by the original certificate structure. -/
theorem checkedAt_of_packed {r : Template} {num den : ℕ}
    (hnum : num ≤ 400000) (hden : den ≤ 100000)
    (hsize : 0 < r.R ∧ r.R%32 = 0)
    (hspan : r.R ≤ r.A ∧ r.A < r.B ∧ 2*r.B ≤ 3*r.R)
    (hD : 0 < r.D) (hD' : r.D ≤ 2^32)
    (hpos : checkedBlocks (posTest r) (r.R/32))
    (hdiv : r.R%256 = 0)
    (hedge : ∀ k < 4*r.R/256, edgeVec r 256 (256*(k:ℤ)) = true)
    (hcell : ∀ k < r.R/256, cellVec r 256 (256*(k:ℤ)) num den = true) :
    Checked r num den := by
  refine ⟨hsize, hspan, hpos, checkedBlocks_of_range (fun k hk => ?_),
    checkedBlocks_of_range (fun k hk => ?_)⟩
  · rw [edgeTest_reflect]
    have hK : k/256 < 4*r.R/256 := by omega
    have hI := Nat.mod_lt k (by decide : 0 < 256)
    have h := edgeVec_sound hD hD' hspan.2.1.le (hedge _ hK) hI
    have hv : 256*((k/256:ℕ):ℤ)+(k%256:ℕ) = k := by omega
    rwa [hv] at h
  · rw [cellTest_reflect]
    have hK : k/256 < r.R/256 := by omega
    have hI := Nat.mod_lt k (by decide : 0 < 256)
    have h := cellVec_soundAt hnum hden hspan.2.1.le (hcell _ hK) hI
    have hv : 256*((k/256:ℕ):ℤ)+(k%256:ℕ) = k := by omega
    rwa [hv] at h

theorem checkedAt_of_fastPacked {r : Template} {num den : ℕ}
    (hnum : num ≤ 400000) (hden : den ≤ 100000)
    (hsize : 0 < r.R ∧ r.R%32 = 0)
    (hspan : r.R ≤ r.A ∧ r.A < r.B ∧ 2*r.B ≤ 3*r.R)
    (hD : 0 < r.D) (hD' : r.D ≤ 2^32)
    (hpos : checkedBlocks (posTest r) (r.R/32))
    (hdiv : r.R%256 = 0)
    (hedge : ∀ k < 4*r.R/256, edgeVecFast r 256 (256*(k:ℤ)) = true)
    (hcell : ∀ k < r.R/256, cellVec r 256 (256*(k:ℤ)) num den = true) :
    Checked r num den := by
  apply checkedAt_of_packed hnum hden hsize hspan hD hD' hpos hdiv _ hcell
  intro k hk
  rw [← edgeVecFast_eq r _ _ hD hD' hspan.2.1.le]
  exact hedge k hk

theorem checkedAt_of_gatheredPacked {r : Template} {num den : ℕ}
    (hnum : num ≤ 400000) (hden : den ≤ 100000)
    (hsize : 0 < r.R ∧ r.R%32 = 0)
    (hspan : r.R ≤ r.A ∧ r.A < r.B ∧ 2*r.B ≤ 3*r.R)
    (hD : 0 < r.D) (hD' : r.D ≤ 2^32)
    (hpos : checkedBlocks (posTest r) (r.R/32))
    (hdiv : r.R%256 = 0)
    (hedge : ∀ k < 4*r.R/256, edgeVecGathered r 256 (256*(k:ℤ)) = true)
    (hcell : ∀ k < r.R/256, cellVecGathered r 256 (256*(k:ℤ)) num den = true) :
    Checked r num den := by
  apply checkedAt_of_fastPacked hnum hden hsize hspan hD hD' hpos hdiv
  · intro k hk
    rw [← edgeVecGathered_eq r _ _ hD hD']
    exact hedge k hk
  · intro k hk
    rw [← cellVecGathered_eq]
    exact hcell k hk

theorem checkedAt_of_chunkedPacked {r : Template} {num den : ℕ}
    (hnum : num ≤ 400000) (hden : den ≤ 100000)
    (hsize : 0 < r.R ∧ r.R%32 = 0)
    (hspan : r.R ≤ r.A ∧ r.A < r.B ∧ 2*r.B ≤ 3*r.R)
    (hD : 0 < r.D) (hD' : r.D ≤ 2^32)
    (hpos : checkedBlocks (posTest r) (r.R/32))
    (hdiv : r.R%256 = 0)
    (hedge : ∀ k < 4*r.R/256, edgeVecGathered r 256 (256*(k:ℤ)) = true)
    (hcell : ∀ k < r.R/256, cellVecChunked r 256 (256*(k:ℤ)) num den = true) :
    Checked r num den := by
  apply checkedAt_of_gatheredPacked hnum hden hsize hspan hD hD' hpos hdiv hedge
  intro k hk
  rw [← cellVecChunked_eq]
  exact hcell k hk

theorem checkedAt_of_unitPacked {r : Template} {num den : ℕ}
    (hnum : num ≤ 400000) (hden : den ≤ 100000)
    (hsize : 0 < r.R ∧ r.R%32 = 0)
    (hspan : r.R ≤ r.A ∧ r.A < r.B ∧ 2*r.B ≤ 3*r.R)
    (hD : 0 < r.D) (hD' : r.D ≤ 2^32)
    (hpos : checkedBlocks (posTest r) (r.R/32))
    (hdiv : r.R%256 = 0)
    (hedge : ∀ k < 4*r.R/256, edgeVecUnit r 256 (256*(k:ℤ)) = true)
    (hcell : ∀ k < r.R/256, cellVecChunked r 256 (256*(k:ℤ)) num den = true) :
    Checked r num den := by
  apply checkedAt_of_chunkedPacked hnum hden hsize hspan hD hD' hpos hdiv _ hcell
  intro k hk
  rw [← edgeVecUnit_eq r _ _ hD hD']
  exact hedge k hk

theorem checked_of_packed {r : Template}
    (hsize : 0 < r.R ∧ r.R%32 = 0)
    (hspan : r.R ≤ r.A ∧ r.A < r.B ∧ 2*r.B ≤ 3*r.R)
    (hD : 0 < r.D) (hD' : r.D ≤ 2^32)
    (hpos : checkedBlocks (posTest r) (r.R/32))
    (hdiv : r.R%256 = 0)
    (hedge : ∀ k < 4*r.R/256, edgeVec r 256 (256*(k:ℤ)) = true)
    (hcell : ∀ k < r.R/256, cellVec r 256 (256*(k:ℤ)) = true) :
    Checked r :=
  checkedAt_of_packed (by decide) (by decide) hsize hspan hD hD' hpos hdiv hedge hcell

end Favard.BalancedEndpointInverse
