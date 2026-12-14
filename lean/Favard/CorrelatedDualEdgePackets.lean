import Favard.CorrelatedDualReplay
import Favard.DualRowsSegments
import Favard.PackedDualWindow

/-! Packed replay of vertex inequalities, sampling each fixed shared parameter. -/
namespace Favard.DualCorrelated

open DualRows (Template limb knot unit ratio edgeAbs knotSpanPack knotSpanPack_eq forwardLimbPacket
  forwardLimbPacket_eq)
open PackedLanes

private def scaledTemplate (r : Template) (s : ℕ) : Template := { r with R := s*r.R, D := s*r.D }

private theorem knot_coarse {r : Template} {M : ℕ} (hR : r.R = r.D*M) (hD : 0 < r.D)
    (hEnd : limb r.ordinates M = 0) (e : ℤ) :
    knot r e = integerSpline r.D (coarseKnots r M) e := by
  have hw (k : ℤ) : coarseKnots r M (-k) = coarseKnots r M k := by simp [coarseKnots]
  suffices h : ∀ j : ℕ, knot r j = integerSpline r.D (coarseKnots r M) j from by
    by_cases he : 0 ≤ e
    · simpa [Int.toNat_of_nonneg he] using h e.toNat
    · have hm : 0 ≤ -e := by omega
      simpa only [Int.toNat_of_nonneg hm,DualRows.knot_reflect,integerSpline_even hD _ hw]
        using h (-e).toNat
  intro j
  have hdiv : (↑(j/r.D):ℤ)=(j:ℤ)/r.D := Int.natCast_ediv ..
  have hmod : (↑(j%r.D):ℤ)=(j:ℤ)%r.D := Int.natCast_emod ..
  simp only [knot,integerSpline,← hdiv,← hmod,Int.natAbs_natCast,Int.toNat_natCast,
    ← Int.natCast_succ,coarseKnots]
  by_cases hj : j < r.R
  · have hq : j/r.D < M := (Nat.div_lt_iff_lt_mul hD).mpr (by rwa [Nat.mul_comm,← hR])
    have hq' : j/r.D+1 ≤ M := by omega
    rw [ite_eq_right (by omega : ¬ j ≥ r.R),ite_eq_left hq]
    by_cases hq'' : j/r.D+1 < M
    · rw [ite_eq_left hq'']
    · rw [ite_eq_right hq'',show j/r.D+1=M by omega,hEnd]
  · have hq : M ≤ j/r.D := (Nat.le_div_iff_mul_le hD).mpr (by rw [Nat.mul_comm,← hR]; omega)
    simp [show j ≥ r.R by omega,not_lt_of_ge hq,show ¬ j/r.D+1<M by omega]

private theorem knot_half (r : Template) (M : ℕ) (hR : r.R = r.D*M)
    (hD : 0 < r.D) (hEnd : limb r.ordinates M = 0) (X q : ℤ) :
    integerSpline (2*r.D) (coarseKnots r M) (2*X+q) =
      (2-(q%2).toNat)*knot r (X+q/2)+(q%2).toNat*knot r (X+q/2+1) := by
  let w := coarseKnots r M
  let t := (q%2).toNat
  let k := X+q/2
  have ht₂ : t ≤ 2 := by omega
  have ht : (t:ℝ)/2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one (by norm_num)).mpr (by exact_mod_cast ht₂)⟩
  have hId : 2*X+q = 2*k+t := by dsimp [k,t]; omega
  have hIdR : (2:ℝ)*(X:ℝ)+(q:ℝ) = 2*(k:ℝ)+t := by exact_mod_cast hId
  have hD' : (r.D:ℝ) ≠ 0 := by positivity
  have hs := knotSpline_refine (fun z => (w z:ℝ)) (D := (r.D:ℤ)) (by exact_mod_cast hD) k ht
  have heq : ((2:ℝ)*(X:ℝ)+(q:ℝ))/(2*(r.D:ℝ)) = ((k:ℝ)+(t:ℝ)/2)/r.D := by
    rw [hIdR]; field_simp
  have hd : 0 < 2*r.D := by omega
  have hn : (integerSpline (2*r.D) w (2*X+q):ℝ) =
      (((2-t)*knot r k+t*knot r (k+1):ℕ):ℝ) := by
    simp only [integerSpline_exact hd,Nat.cast_mul,Nat.cast_ofNat,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    rw [heq]
    simp only [Int.cast_natCast] at hs
    rw [hs,knot_coarse hR hD hEnd,knot_coarse hR hD hEnd]
    push_cast [Nat.cast_sub ht₂]
    simp only [integerSpline_exact hD,Int.cast_add,w,k]
    ring
  exact_mod_cast hn

private def width : ℕ := 160

private def halfPacket (r : Template) (n : ℕ) (e q : ℤ) : ℕ :=
  let t := (q%2).toNat
  let k := e+q/2
  (2-t)*knotSpanPack width r n n k+t*knotSpanPack width r n n (k+1)

private theorem halfPacket_eq {r : Template} {M : ℕ} (hR : r.R = r.D*M)
    (hD : 0 < r.D) (hEnd : limb r.ordinates M = 0) (n : ℕ) (e q : ℤ) :
    halfPacket r n e q = pack width n
      (fun j => integerSpline (2*r.D) (coarseKnots r M) (2*(e+j)+q)) := by
  simp only [halfPacket,knotSpanPack_eq width r (by decide) hD n n _ (Nat.le_refl n),
    pack_scale,pack_add]
  apply pack_congr
  intro j _
  rw [knot_half r M hR hD hEnd]
  rw [show e+q/2+(j:ℤ)=e+j+q/2 by omega,show e+q/2+1+(j:ℤ)=e+j+q/2+1 by omega]

private def denPacket (r : Template) (n : ℕ) (e Y : ℤ) : ℕ :=
  let s := 6*(r.R:ℤ)
  let P := fun t => halfPacket r n e t + halfPacket r n e (-t)
  4*halfPacket r n e 0+2*P Y+2*P (s-Y)+P s+P (2*Y-s)

private theorem denPacket_eq {r : Template} {M : ℕ} (hR : r.R = r.D*M)
    (hD : 0 < r.D) (hEnd : limb r.ordinates M = 0) (n : ℕ) (e Y : ℤ) :
    denPacket r n e Y = pack width n (fun j =>
      integerDenominator r.D M (coarseKnots r M) (e+j) Y) := by
  simp only [denPacket,halfPacket_eq hR hD hEnd,pack_scale,pack_add]
  apply pack_congr
  intro j _
  rw [← fastIntegerDenominator_eq,fastIntegerDenominator]
  have h : 6*(r.R:ℤ) = 6*(M:ℤ)*(r.D:ℤ) := by rw [hR,Int.natCast_mul]; ring
  simp only [h,add_zero,sub_eq_add_neg]

private def numPacket (r : Template) (n : ℕ) (e : ℤ) : ℕ :=
  knotSpanPack width (scaledTemplate r 4) n n e

private theorem numPacket_eq {r : Template} {M : ℕ} (hR : r.R = r.D*M)
    (hD : 0 < r.D) (hEnd : limb r.ordinates M = 0) (n : ℕ) (e : ℤ) :
    numPacket r n e = pack width n (fun j => integerSpline (4*r.D) (coarseKnots r M) (e+j)) := by
  rw [numPacket,knotSpanPack_eq _ _ (by decide) (by simp [scaledTemplate,hD]) _ _ _ (Nat.le_refl n)]
  apply pack_congr
  intro j _
  have hR' : (scaledTemplate r 4).R = (scaledTemplate r 4).D*M := by simp [scaledTemplate,hR,Nat.mul_assoc]
  rw [knot_coarse hR' (by simp [scaledTemplate,hD]) hEnd]
  rfl

private theorem ratioPacket_eq (r : Template) {n : ℕ} (hn : n ≤ 256) (e : ℕ) :
    forwardLimbPacket width n r.ratios e = pack width n (fun j => ratio r ((e+j:ℕ):ℤ)) := by
  rw [forwardLimbPacket_eq (by decide) hn]
  apply pack_congr
  intro j _
  dsimp only [ratio,edgeAbs]
  rw [ite_eq_left (by positivity),Int.toNat_natCast]

def edgePacketOK (r : Template) (n e : ℕ) : Bool :=
  let ratios := forwardLimbPacket width n r.ratios e
  leAll width n (ones width n) ratios &&
    (List.range (2*(r.B-r.A)+1)).all (fun j =>
      let Y : ℤ := 2*(r.A:ℤ)+j
      leAll width n ((2*unit)*numPacket r n e)
        (mulBits width n (denPacket r n e Y) ratios 32) &&
      leAll width n ((2*unit)*numPacket r n ((e:ℤ)+1))
        (mulBits width n (denPacket r n ((e:ℤ)+1) Y) ratios 32))

private theorem spline_bound {D : ℕ} (hD : 0 < D) (w : ℤ → ℕ)
    (hw : ∀ k, w k ≤ 2^32) (e : ℤ) : integerSpline D w e ≤ D*2^32 := by
  have hD' : 0 < (D:ℤ) := by exact_mod_cast hD
  have ht₀ := Int.emod_nonneg e hD'.ne'
  have ht₁ := Int.emod_lt_of_pos e hD'
  have ht : (e%(D:ℤ)).toNat ≤ D := by omega
  unfold integerSpline
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ (hw _)) (Nat.mul_le_mul_left _ (hw _))).trans_eq
    (by rw [← Nat.add_mul,Nat.sub_add_cancel ht])

private theorem den_bound {r : Template} {M : ℕ} (hD : 0 < r.D) (e Y : ℤ) :
    integerDenominator r.D M (coarseKnots r M) e Y ≤ 16*(2*r.D*2^32) := by
  have hw (k : ℤ) : coarseKnots r M k ≤ 2^32 := by
    unfold coarseKnots
    split
    · exact (Nat.mod_lt _ (by decide)).le
    · omega
  have h (X : ℤ) : integerSpline (2*r.D) (coarseKnots r M) X ≤ 2*r.D*2^32 :=
    spline_bound (by omega) _ hw X
  simp only [← fastIntegerDenominator_eq,fastIntegerDenominator]
  linarith only [h (2*e),h (2*e+Y),h (2*e-Y),h (2*e+(6*(M:ℤ)*(r.D:ℤ)-Y)),
    h (2*e-(6*(M:ℤ)*(r.D:ℤ)-Y)),h (2*e+6*(M:ℤ)*(r.D:ℤ)),h (2*e-6*(M:ℤ)*(r.D:ℤ)),
    h (2*e+(2*Y-6*(M:ℤ)*(r.D:ℤ))),h (2*e-(2*Y-6*(M:ℤ)*(r.D:ℤ)))]

theorem edgePacketOK_sound {r : Template} {M n e : ℕ} (hR : r.R = r.D*M)
    (hD : 0 < r.D) (hD' : r.D ≤ 2^32) (hEnd : limb r.ordinates M = 0)
    (hn : n ≤ 256) (h : edgePacketOK r n e = true) {i : ℕ} (hi : i < n) :
    edgeOK r M ((e+i:ℕ):ℤ) = true := by
  let v := fun j : ℕ => ratio r ((e+j:ℕ):ℤ)
  have hv (j : ℕ) : v j < 2^32 := Nat.mod_lt _ (by decide)
  have hv₀ (j : ℕ) : v j < 2^width := (hv j).trans (by decide)
  have hp := pack_fits (fun j (_ : j < n) => hv₀ j)
  have hv' (j : ℕ) : v j < 2^(width-1) := (hv j).trans (by decide)
  have hN (x : ℤ) : (2*unit)*integerSpline (4*r.D) (coarseKnots r M) x < 2^(width-1) := by
    have hw (k : ℤ) : coarseKnots r M k ≤ 2^32 := by
      unfold coarseKnots
      split
      · exact (Nat.mod_lt _ (by decide)).le
      · omega
    have h₁ := spline_bound (by omega : 0 < 4*r.D) _ hw x
    have h₂ : 4*r.D*2^32 ≤ 2^66 := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD')).trans_eq (by decide)
    exact (Nat.mul_le_mul_left _ (h₁.trans h₂)).trans_lt (by decide)
  simp only [edgePacketOK,ratioPacket_eq r hn,Bool.and_eq_true] at h
  have hpos := leAll_sound (by decide : 0 < width) (fits_ones (by decide : 0 < width) n) hp
    (fun j hj => by rw [lane_ones (by decide) hj]; decide)
    (fun j hj => by rw [lane_pack (fun k _ => hv₀ k) hj]; exact hv' j) h.1 hi
  rw [lane_ones (by decide) hi,lane_pack (fun j _ => hv₀ j) hi] at hpos
  have hPair (E Y : ℤ) (hc : leAll width n ((2*unit)*numPacket r n E)
      (mulBits width n (denPacket r n E Y) (pack width n v) 32) = true) :
      (2*unit)*integerSpline (4*r.D) (coarseKnots r M) (E+i) ≤
      v i * fastIntegerDenominator r.D M (coarseKnots r M) (E+i) Y := by
    let d := fun j : ℕ => integerDenominator r.D M (coarseKnots r M) (E+j) Y
    have hd (j : ℕ) : d j ≤ 2^69 := (den_bound hD _ _).trans
      ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD'))).trans_eq (by decide))
    have hdp (j : ℕ) : d j * v j < 2^(width-1) :=
      (Nat.mul_le_mul (hd j) (hv j).le).trans_lt (by decide)
    have hdf := pack_fits (fun j (_ : j < n) => (hd j).trans_lt (by decide : 2^69 < 2^width))
    have hf (j : ℕ) (hj : j < n) : lane width (pack width n d) j * lane width (pack width n v) j < 2^width := by
      rw [lane_pack (fun k _ => (hd k).trans_lt (by decide : 2^69 < 2^width)) hj,
        lane_pack (fun k _ => hv₀ k) hj]
      exact (hdp j).trans (by decide)
    have hm := fits_mulBits hdf (by decide : 32 ≤ width) hf
    have hl (j : ℕ) (hj : j < n) : lane width (mulBits width n (pack width n d) (pack width n v) 32) j =
        d j * v j := by
      rw [lane_mulBits hdf (by decide) hf hj,
        lane_pack (fun k _ => (hd k).trans_lt (by decide : 2^69 < 2^width)) hj,
        lane_pack (fun k _ => hv₀ k) hj,Nat.mod_eq_of_lt (hv j)]
    rw [numPacket_eq hR hD hEnd,denPacket_eq hR hD hEnd,pack_scale] at hc
    have hg (j : ℕ) (_ : j < n) :
        (2*unit)*integerSpline (4*r.D) (coarseKnots r M) (E+j) < 2^width :=
      (hN _).trans (by decide)
    have hh := leAll_sound (by decide : 0 < width) (pack_fits hg) hm
      (fun j hj => by rw [lane_pack hg hj]; exact hN _) (fun j hj => by rw [hl j hj]; exact hdp j) hc hi
    simpa only [lane_pack hg hi,hl i hi,fastIntegerDenominator_eq,Nat.mul_comm (d i),d] using hh
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by exact hpos),List.all_eq_true.mpr ?_⟩
  intro j hj
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h.2 _ hj)
  apply decide_eq_true
  have hX : ((e+i:ℕ):ℤ) = (e:ℤ)+i := by push_cast; rfl
  have hX' : ((e+i:ℕ):ℤ)+1 = (e:ℤ)+1+i := by push_cast; ring
  exact ⟨by simpa only [← hX,v] using hPair _ _ h₁,
    by simpa only [← hX',v] using hPair _ _ h₂⟩

end Favard.DualCorrelated
