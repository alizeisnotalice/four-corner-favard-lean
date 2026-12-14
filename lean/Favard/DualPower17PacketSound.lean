import Favard.DualPower17Packet
import Favard.DualPower17Tangent

namespace Favard.DualPower17

open DualRows PackedLanes

private theorem packedMultiply {n bits : ℕ} {f g : ℕ → ℕ} (hk : bits ≤ packetWidth)
    (hf : ∀ i < n, f i < 2^packetWidth) (hg : ∀ i < n, g i < 2^bits)
    (hfg : ∀ i < n, f i*g i < 2^packetWidth) :
    mulBits packetWidth n (pack packetWidth n f) (pack packetWidth n g) bits =
      pack packetWidth n (fun i => f i*g i) := by
  have hg' (i : ℕ) (hi : i<n) : g i < 2^packetWidth :=
    (hg i hi).trans_le (Nat.pow_le_pow_right (by decide) hk)
  have hfit := pack_fits hf
  have hp (i : ℕ) (hi : i<n) :
      lane packetWidth (pack packetWidth n f) i*lane packetWidth (pack packetWidth n g) i <
        2^packetWidth := by rw [lane_pack hf hi,lane_pack hg' hi]; exact hfg i hi
  rw [← pack_lanes (fits_mulBits hfit hk hp)]
  apply pack_congr
  intro i hi
  rw [lane_mulBits hfit hk hp hi, lane_pack hf hi, lane_pack hg' hi, Nat.mod_eq_of_lt (hg i hi)]

private theorem packedCompare {n : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ i < n, f i < 2^(packetWidth-1))
    (hg : ∀ i < n, g i < 2^(packetWidth-1))
    (h : leAll packetWidth n (pack packetWidth n f) (pack packetWidth n g) = true)
    {i : ℕ} (hi : i<n) : f i ≤ g i := by
  have hf' (j : ℕ) (hj : j<n) : f j < 2^packetWidth := (hf j hj).trans (by decide)
  have hg' (j : ℕ) (hj : j<n) : g j < 2^packetWidth := (hg j hj).trans (by decide)
  simpa only [lane_pack hf' hi,lane_pack hg' hi] using
    leAll_sound (by decide : 0 < packetWidth) (pack_fits hf') (pack_fits hg')
      (fun j hj => by rw [lane_pack hf' hj]; exact hf j hj)
      (fun j hj => by rw [lane_pack hg' hj]; exact hg j hj) h hi

private theorem packetConstant (n b : ℕ) :
    constant packetWidth n b = pack packetWidth n (fun _ => b) := by
  simp only [constant, ones_eq_pack (by decide : 0 < packetWidth), pack_scale, Nat.mul_one]

def coefficientLimb (low high : ℕ) (e : ℤ) : ℕ :=
  limb low (edgeAbs e) + 2^32*limb high (edgeAbs e)

private theorem coefficientPacket_eq {low high n : ℕ} (e : ℤ) (hn : n≤256) :
    coefficientPacket low high n e = pack packetWidth n (fun i => coefficientLimb low high (e+i)) := by
  change signedLimbPacket packetWidth n low e + 2^32*signedLimbPacket packetWidth n high e = _
  rw [signedLimbPacket_eq _ (by decide) hn, signedLimbPacket_eq _ (by decide) hn,
    pack_scale, pack_add]
  rfl

private theorem limbBound (a i : ℕ) : limb a i < 2^32 := Nat.mod_lt _ (by decide)

theorem coefficientPacket_sound {r : Template} {low high n : ℕ} {e : ℤ}
    (hn : n≤256) (h : coefficientPacketOK r low high n e = true) {i : ℕ} (hi : i<n) :
    tangentNumerator unit (ratio r (e+i))*cellWeight r ((e+i)/4) ≤
      (8*unit^3)*coefficientLimb low high (e+i) := by
  let q (j : ℕ) := ratio r (e+j)
  let w (j : ℕ) := cellWeight r ((e+j)/4)
  let v (j : ℕ) := coefficientLimb low high (e+j)
  have hqvec : signedRatioPacket packetWidth n r e = pack packetWidth n q :=
    signedRatioPacket_eq _ _ (by decide) hn
  have hwvec : edgeWeightPacket packetWidth n r e = pack packetWidth n w :=
    edgeWeightPacket_eq _ _ (by decide) hn
  have hq32 (j : ℕ) : q j < 2^32 := limbBound ..
  have hw32 (j : ℕ) : w j < 2^32 := by
    unfold w cellWeight
    split
    · exact limbBound ..
    · decide
  have hv64 (j : ℕ) : v j < 2^64 := by
    have h₁ := limbBound low (edgeAbs (e+j))
    have h₂ := limbBound high (edgeAbs (e+j))
    change limb low (edgeAbs (e+j)) + 2^32*limb high (edgeAbs (e+j)) < 2^64
    omega
  change (_ && _ && _) = true at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hq0,hw0⟩,hprod⟩ := h
  rw [hqvec,packetConstant] at hq0
  rw [hwvec,packetConstant] at hw0
  have hq (j : ℕ) (hj : j<n) : q j ≤ 4*unit := packedCompare
    (fun k _ => (hq32 k).trans (by decide)) (fun _ _ => by decide) hq0 hj
  have hw (j : ℕ) (hj : j<n) : w j ≤ 10000000 := packedCompare
    (fun k _ => (hw32 k).trans (by decide)) (fun _ _ => by decide) hw0 hj
  have hq22 (j : ℕ) (hj : j<n) : q j < 2^22 := (hq j hj).trans_lt (by decide)
  have hw24 (j : ℕ) (hj : j<n) : w j < 2^24 := (hw j hj).trans_lt (by decide)
  have hsquare (j : ℕ) (hj : j<n) : q j*q j ≤ (4*unit)*(4*unit) :=
    Nat.mul_le_mul (hq j hj) (hq j hj)
  have hcube (j : ℕ) (hj : j<n) : q j*q j*q j ≤ (4*unit)*(4*unit)*(4*unit) :=
    Nat.mul_le_mul (hsquare j hj) (hq j hj)
  have hadd (j : ℕ) (hj : j<n) : q j+7*unit ≤ 4*unit+7*unit :=
    Nat.add_le_add_right (hq j hj) _
  have hnum (j : ℕ) (hj : j<n) :
      q j*q j*q j*(q j+7*unit) ≤ (4*unit)*(4*unit)*(4*unit)*(4*unit+7*unit) :=
    Nat.mul_le_mul (hcube j hj) (hadd j hj)
  have hbound (j : ℕ) (hj : j<n) :
      q j*q j*q j*(q j+7*unit)*w j ≤
        (4*unit)*(4*unit)*(4*unit)*(4*unit+7*unit)*10000000 :=
    Nat.mul_le_mul (hnum j hj) (hw j hj)
  rw [hqvec, hwvec, packetConstant, pack_add, coefficientPacket_eq _ hn, pack_scale] at hprod
  rw [packedMultiply (by decide) (fun k _ => (hq32 k).trans (by decide)) hq22
        (fun k hk => (hsquare k hk).trans_lt (by decide)),
      packedMultiply (by decide) (fun k hk => (hsquare k hk).trans_lt (by decide)) hq22
        (fun k hk => (hcube k hk).trans_lt (by decide)),
      packedMultiply (by decide) (fun k hk => (hcube k hk).trans_lt (by decide))
        (fun k hk => (hadd k hk).trans_lt (by decide)) (fun k hk => (hnum k hk).trans_lt (by decide)),
      packedMultiply (by decide) (fun k hk => (hnum k hk).trans_lt (by decide)) hw24
        (fun k hk => (hbound k hk).trans_lt (by decide))] at hprod
  have hlim (j : ℕ) (_ : j<n) : (8*unit^3)*v j < 2^(packetWidth-1) :=
    (Nat.mul_le_mul_left _ (hv64 j).le).trans_lt (by decide)
  have hh := packedCompare (fun k hk => (hbound k hk).trans_lt (by decide)) hlim hprod hi
  simpa only [tangentNumerator, q, w, v, pow_succ, pow_zero, one_mul, Nat.add_comm (7*unit)] using hh

private theorem packetMax {n : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ j<n, f j < 2^(packetWidth-1)) (hg : ∀ j<n, g j < 2^(packetWidth-1)) :
    maxVec packetWidth n (pack packetWidth n f) (pack packetWidth n g) =
      pack packetWidth n (fun i => max (f i) (g i)) := by
  have hf' (j : ℕ) (hj : j<n) : f j < 2^packetWidth := (hf j hj).trans (by decide)
  have hg' (j : ℕ) (hj : j<n) : g j < 2^packetWidth := (hg j hj).trans (by decide)
  have hF := pack_fits hf'
  have hG := pack_fits hg'
  rw [← pack_lanes (fits_maxVec hF hG)]
  apply pack_congr
  intro i hi
  rw [lane_maxVec (by decide) hF hG
    (fun j hj => by rw [lane_pack hf' hj]; exact hf j hj)
    (fun j hj => by rw [lane_pack hg' hj]; exact hg j hj) hi,
    lane_pack hf' hi, lane_pack hg' hi]

private theorem packedWindow {m n k : ℕ} {f : ℕ → ℕ}
    (hf : ∀ j<m, f j < 2^packetWidth) (hk : k+n ≤ m) :
    window packetWidth n (pack packetWidth m f) k =
      pack packetWidth n (fun j => f (k+j)) := by
  rw [← pack_lanes (fits_window ..)]
  apply pack_congr
  intro i hi
  rw [lane_window hi, lane_pack hf (by omega : k+i<m)]

private theorem maxAt_bound {B : ℕ} {f : ℤ → ℕ} {e : ℤ} {k : ℕ}
    (hf : ∀ j ≤ k, f (e+(j:ℕ)) < B) : maxAt f e k < B := by
  induction k with
  | zero => simpa [maxAt] using hf 0 (by omega)
  | succ k ih =>
    rw [maxAt, max_lt_iff]
    exact ⟨hf (k+1) (by omega), ih (fun j hj => hf j (by omega))⟩

private theorem packedMaximum {m n k : ℕ} {f : ℕ → ℕ} {v : ℤ → ℕ} {e : ℤ}
    (hf : ∀ j<m, f j < 2^(packetWidth-1)) (hm : n+k ≤ m)
    (hvalues : ∀ j<m, f j = v (e+j)) :
    maxPacketWindows n (pack packetWidth m f) k =
      pack packetWidth n (fun j => maxAt v (e+j) k) := by
  have hf' (j : ℕ) (hj : j<m) : f j < 2^packetWidth := (hf j hj).trans (by decide)
  induction k with
  | zero =>
    rw [maxPacketWindows, packedWindow hf' (by omega : 0+n≤m)]
    apply pack_congr
    intro i hi
    simpa [maxAt] using hvalues i (by omega)
  | succ k ih =>
    rw [maxPacketWindows, packedWindow hf' (by omega : k+1+n≤m), ih (by omega)]
    rw [packetMax (fun j hj => hf _ (by omega)) (fun j hj => maxAt_bound (fun a ha => by
      have hidx : j+a < m := by omega
      rw [show e+(j:ℤ)+(a:ℤ)= e+((j+a:ℕ):ℤ) by omega, ← hvalues _ hidx]
      exact hf _ hidx))]
    apply pack_congr
    intro i hi
    rw [maxAt, hvalues _ (by omega)]
    congr 2
    omega

theorem tangentCellPacket_sound {r : Template} {low high bound n : ℕ} {e : ℤ}
    (hab : r.A ≤ r.B) (hbound : bound ≤ 200000)
    (he : 0 ≤ e) (hn : n ≤ 256) (hr : e.toNat+n ≤ r.R)
    (hspan : ∀ d, n+(hi r d-lo r d).toNat ≤ 256)
    (h : tangentCellPacketOK r low high bound n e = true) {i : ℕ} (hidx : i<n) :
    sum16 (fun d => maxAt (coefficientLimb low high) (e+(i:ℕ)-hi r d) (hi r d-lo r d).toNat)
      ≤ 160*bound*cellWeight r (e+i) := by
  let v := coefficientLimb low high
  have hv (x : ℤ) : v x < 2^64 := by
    have h₁ := limbBound low (edgeAbs x)
    have h₂ := limbBound high (edgeAbs x)
    change limb low (edgeAbs x) + 2^32*limb high (edgeAbs x) < 2^64
    omega
  let m (x : ℤ) (d : Digit) := maxAt v (x-hi r d) (hi r d-lo r d).toNat
  have hM (x : ℤ) (d : Digit) : m x d < 2^64 := maxAt_bound (fun j _ => hv _)
  have hsum (x : ℤ) : sum16 (m x) < 2^(packetWidth-1) := by
    change sum16 (m x) < (2:ℕ)^159
    unfold sum16
    have := hM x (0,0); have := hM x (0,1); have := hM x (0,2); have := hM x (0,3)
    have := hM x (1,0); have := hM x (1,1); have := hM x (1,2); have := hM x (1,3)
    have := hM x (2,0); have := hM x (2,1); have := hM x (2,2); have := hM x (2,3)
    have := hM x (3,0); have := hM x (3,1); have := hM x (3,2); have := hM x (3,3)
    omega
  have hB (x : ℤ) : 160*bound*cellWeight r x < 2^(packetWidth-1) := by
    have hw : cellWeight r x ≤ 2^32 := by
      unfold cellWeight
      split
      · exact (limbBound ..).le
      · decide
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 160 hbound) hw).trans_lt (by decide)
  have hwv : forwardLimbPacket packetWidth n r.weights e.toNat =
      pack packetWidth n (fun i => cellWeight r (e+i)) := by
    simpa only [Int.toNat_of_nonneg he] using
      forwardWeightPacket_eq r (by decide : 32≤packetWidth) hn hr
  have hs (d : Digit) : maxPacketWindows n
      (coefficientPacket low high (n+(hi r d-lo r d).toNat) (e-hi r d)) (hi r d-lo r d).toNat =
      pack packetWidth n (fun i => m (e+i) d) := by
    rw [coefficientPacket_eq _ (hspan d), packedMaximum
        (fun j _ => (hv _).trans (by decide))
        (Nat.le_refl _) (fun j _ => rfl)]
    apply pack_congr
    intro i hindex
    dsimp [m]
    rw [show e-hi r d+(i:ℤ) = e+i-hi r d by omega]
  unfold tangentCellPacketOK at h
  rw [hwv, pack_scale, sumBands_eq r _ hab] at h
  simp only [hs, sum16, pack_add] at h
  exact packedCompare (fun j _ => hsum _) (fun j _ => hB _) h hidx

#print axioms coefficientPacket_sound
#print axioms tangentCellPacket_sound

end Favard.DualPower17
