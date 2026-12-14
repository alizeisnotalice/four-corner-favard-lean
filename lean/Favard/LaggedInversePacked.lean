import Favard.LaggedInverseBands
import Favard.LaggedInverseReflect
import Favard.PackedLanes

/-! Packed finite arithmetic certificates for the spatial fifth inverse moment. -/
namespace Favard.LaggedInverse
open PackedLanes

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

def denominatorVec (r : Template) (n : ℕ) (e : ℤ) : ℕ :=
  sumBands r (fun lo hi =>
    let k := (hi-lo).toNat
    minWindows n (sample (n+k) (e+lo) (knot r)) k)

def majorantVec (r : Template) (n : ℕ) (e : ℤ) : ℕ :=
  sumBands r (fun lo hi =>
    let k := (hi-lo).toNat
    maxWindows n (sample (n+k) (e-hi) (coeffNat r)) k)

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
  simp only [denominatorVec, he]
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
  simp only [majorantVec, he]
  simp only [sample]
  rw [pack_sumBands]
  apply pack_congr
  intro i hi
  simp only [← fastMajorant_correct r _ hab, fastMajorant]
  congr 1
  funext lo hi
  rw [show e-hi+(i:ℤ) = e+(i:ℤ)-hi by omega]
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
  let ratios := sample n e (ratio r)
  leAll width n (unit * sample n e (numerator r))
    (mulBits width n (denominatorVec r n e) ratios 32) &&
  leAll width n (unit * sample n (e+1) (numerator r))
    (mulBits width n (denominatorVec r n (e+1)) ratios 32)

def cellVec (r : Template) (n : ℕ) (e : ℤ) : Bool :=
  leAll width n (10 * majorantVec r n e)
    (23 * 16 * unit^6 * sample n e (cellWeight r))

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
  simp only [edgeVec, Bool.and_eq_true] at h
  have ⟨h0,h1⟩ := h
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
    · exact (chunkLimb_lt ..).le
    · decide
  simp only [cellVec, majorantVec_eq r n e hab, sample_scale] at h
  have hh := sample_compare
    (fun t => (Nat.mul_le_mul_left 10 (upperSum_le r t)).trans_lt (by decide))
    (fun t => (Nat.mul_le_mul_left (23*16*unit^6) (hw t)).trans_lt (by decide)) h hi
  exact decide_eq_true hh

/-- The packed tests cover consecutive nonnegative blocks. Reflection gives
the two signed checks required by the original certificate structure. -/
theorem checked_of_packed {r : Template}
    (hsize : 0 < r.R ∧ r.R%32 = 0)
    (hspan : r.R ≤ r.A ∧ r.A < r.B ∧ 2*r.B ≤ 3*r.R)
    (hD : 0 < r.D) (hD' : r.D ≤ 2^32)
    (hpos : checkedBlocks (posTest r) (r.R/32))
    (hdiv : r.R%256 = 0)
    (hedge : ∀ k < 4*r.R/256, edgeVec r 256 (256*(k:ℤ)) = true)
    (hcell : ∀ k < r.R/256, cellVec r 256 (256*(k:ℤ)) = true) :
    Checked r := by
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
    have h := cellVec_sound hspan.2.1.le (hcell _ hK) hI
    have hv : 256*((k/256:ℕ):ℤ)+(k%256:ℕ) = k := by omega
    rwa [hv] at h

end Favard.LaggedInverse
