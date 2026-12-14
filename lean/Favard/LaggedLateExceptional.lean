import Favard.LaggedLateEnergy
import Favard.LaggedRunPositiveRows

/-! A single measurable first-gap exceptional set for the positive stages
and the four archived opposing rows. -/

noncomputable section
open Set MeasureTheory Finset
namespace Favard
open LaggedSchedule BalancedSchedule

def laggedLatePointwise (n : ℕ) (w t C : ℝ) : Prop :=
  (∀ (i : ℕ), i ≤ 192 → ∀ (P : List ℝ) (l : ℕ), laggedShortPrefix 192 P →
    laggedHistoryBeta*w ≤ P.length → P.length+l+1 ≤ n → l ≤ P.length →
    |laggedRunR P (i:ℝ) (l+1) t-laggedRunR P (i:ℝ) l t| ≤ C*Real.exp (w/2-LaggedSchedule.d i*l)) ∧
  (∀ (h : Fin 4) (P : List ℝ) (l : ℕ), laggedShortPrefix 192 P →
    laggedHistoryBeta*w ≤ P.length → P.length+l+1 ≤ n →
    let δ := (LaggedSchedule.opponents[h.val]!.d:ℝ)/Q
    let ν := (nu h.val:ℝ)/Q
    let F := laggedRunR P (-(magnitude h.val:ℝ))
    |F (l+1) t-F l t| ≤ C*Real.exp
      (if l ≤ P.length then w/2-δ*l else (w-(δ+ν)*P.length-(δ-ν)*l)/2))

private theorem laggedLate_bin_dist {x y z u : ℝ} {n : ℕ}
    (hbin : y-x ≤ kernelScale n/2048) (hz : z ∈ Icc x y) (hu : u ∈ Icc x y) :
    |u-z| ≤ 1/((4:ℝ)^n*2048) := by
  have h : |u-z| ≤ y-x :=
    abs_le.mpr ⟨by linarith only [hu.1,hz.2],by linarith only [hz.1,hu.2]⟩
  exact (h.trans hbin).trans_eq (by rw [kernelScale, div_pow, one_pow, div_div])

private theorem laggedLate_active_positive (P : List ℝ) (hp : ∀ h ∈ P, 0 ≤ h ∧ h ≤ 192)
    {x y : ℝ} (hsub : Icc x y ⊆ Icc laggedSlopeAngleLo laggedSlopeAngleHi)
    (hlen : y-x ≤ kernelScale P.length/2048) (z : ℝ) (hz : z ∈ Icc x y) :
    laggedActiveMass (Icc x y) P ≤
      (73*laggedLowerCap)*laggedMixedTest (3*z) P tent := by
  have H (u : ℝ) (hu : u ∈ Icc x y) := laggedSlopeAngle_walls (hsub hu)
  exact (laggedActive_flatLower_le (H z hz) H P hp
    (fun _ hu => laggedLate_bin_dist hlen hz hu)).trans
    ((mul_le_mul_of_nonneg_left (laggedTent_flatLower_compare (H z hz) P hp).2
      (by norm_num : (0:ℝ) ≤ 73)).trans_eq (by ring))

private theorem laggedLate_active_signed {i : Fin 4} {M : ℝ} {G : ℝ → ℝ}
    (hcert : ∀ U ∈ Icc (13821/18432:ℝ) (13827/18432),
      LaggedUpperCertificate U (-(magnitude i.val:ℝ)) (Real.exp ((nu i.val:ℝ)/Q)) G M)
    (P : List ℝ) (hp : ∀ h ∈ P, 0 ≤ h ∧ h ≤ 192) (r : ℕ)
    {x y : ℝ} (hsub : Icc x y ⊆ Icc laggedSlopeAngleLo laggedSlopeAngleHi)
    (hlen : y-x ≤ kernelScale (P++List.replicate r (-(magnitude i.val:ℝ))).length/2048)
    (z : ℝ) (hz : z ∈ Icc x y) :
    laggedActiveMass (Icc x y) (P++List.replicate r (-(magnitude i.val:ℝ))) ≤
      ((73*laggedLowerCap+949*M*laggedLowerCap^2)*Real.exp (((nu i.val:ℝ)/Q)*r))*
        laggedMixedTest (3*z) P tent := by
  have H (u : ℝ) (hu : u ∈ Icc x y) := laggedSlopeAngle_walls (hsub hu)
  have h := laggedActive_opposing_le (hcert _ (H z hz)) (H z hz) H
    (neg_nonpos.mpr (Nat.cast_nonneg _)) P hp r (fun _ hu => laggedLate_bin_dist hlen hz hu)
  rwa [← Real.exp_nat_mul, mul_comm (r:ℝ)] at h

private def signedQ (δ ν : ℝ) (m l : ℕ) : ℝ :=
  if l ≤ m then -δ*l else (-(δ+ν)*m-(δ-ν)*l)/2

private theorem signedQ_threshold (δ ν w : ℝ) (m l : ℕ) :
    w/2+signedQ δ ν m l =
      if l ≤ m then w/2-δ*l else (w-(δ+ν)*m-(δ-ν)*l)/2 := by
  by_cases h : l ≤ m
  · simp only [signedQ, ite_eq_left h]
    ring
  · simp only [signedQ, ite_eq_right h]
    ring

private theorem signedReblock_exponent {δ ν : ℝ} (hp : 0 ≤ δ+ν) (m l : ℕ) :
    let b := min l ((m+l)/2)
    let r := l-b
    ν*(r:ℝ)-δ*b ≤ (δ+ν)/2+signedQ δ ν m l := by
  dsimp only
  by_cases h : l ≤ m
  · have hb : l ≤ (m+l)/2 := by omega
    rw [min_eq_left hb, Nat.sub_self, signedQ, ite_eq_left h, Nat.cast_zero, mul_zero]
    linarith only [hp]
  · have hb : (m+l)/2 ≤ l := by omega
    rw [min_eq_right hb, signedQ, ite_eq_right h]
    let b := (m+l)/2
    change ν*(↑(l-b):ℝ)-δ*b ≤ _
    rw [Nat.cast_sub (show b ≤ l from hb)]
    have hm : (m:ℝ)+l ≤ (2:ℝ)*b+1 := by
      exact_mod_cast (show m+l ≤ 2*b+1 by dsimp [b]; omega)
    have hh := mul_le_mul_of_nonneg_left hm hp
    nlinarith only [hh]

private theorem laggedLate_measurable_family {ι : Type*} [Fintype ι]
    {f : ι → ℝ → ℝ} {q : ι → ℝ} {C w : ℝ}
    (hmeas : ∀ i, Measurable (f i))
    (hf : ∀ i, Integrable (fun t => f i t^2) laggedSlopeMeasure)
    (hL2 : ∀ i, (∫ t, f i t^2 ∂laggedSlopeMeasure) ≤ C*Real.exp (2*q i)) :
    ∃ B : Set ℝ, MeasurableSet B ∧ laggedSlopeMeasure.real B ≤
      (Fintype.card ι:ℝ)*C*Real.exp (-w) ∧
      ∀ t ∉ B, ∀ i, |f i t| ≤ Real.exp (w/2+q i) := by
  let bad (i : ι) := {t | Real.exp (w/2+q i) < |f i t|}
  have hAbs (i : ι) : Measurable (fun t => |f i t|) := by
    simpa only [Real.norm_eq_abs] using (hmeas i).norm
  refine ⟨⋃ i, bad i, MeasurableSet.iUnion (fun i =>
    measurableSet_lt measurable_const (hAbs i)), ?_, ?_⟩
  · refine (measureReal_iUnion_fintype_le bad).trans ?_
    calc
      _ ≤ ∑ _i : ι, C*Real.exp (-w) :=
        Finset.sum_le_sum fun i _ => lagged_square_bad_bound (hf i) (hL2 i)
      _ = _ := by simp [nsmul_eq_mul,mul_assoc]
  · intro t ht i
    exact le_of_not_gt fun h => ht (mem_iUnion.mpr ⟨i,h⟩)

private abbrev LateIndex (n : ℕ) :=
  Fin (n+1) × Fin (n+1) × Fin 193 × Fin (n+1) × (Fin 193 ⊕ Fin 4)

private def latePrefix (j k i : ℕ) : List ℝ :=
  List.replicate j 192 ++ List.replicate k (i:ℝ)

private def lateIndexPrefix {n : ℕ} (j : LateIndex n) : List ℝ :=
  latePrefix j.1 j.2.1 j.2.2.1

private def lateIndexIncrement {n : ℕ} (j : LateIndex n) : ℝ → ℝ :=
  let P := lateIndexPrefix j
  let l := j.2.2.2.1.val
  match j.2.2.2.2 with
  | Sum.inl i => laggedSlopeIncrement P P (i.val:ℝ) (min l P.length)
  | Sum.inr h =>
    let b := min l ((P.length+l)/2)
    let r := l-b
    let a := -(magnitude h.val:ℝ)
    laggedSlopeIncrement P (P++List.replicate r a) a b

private def lateIndexQ {n : ℕ} (j : LateIndex n) : ℝ :=
  let m := (lateIndexPrefix j).length
  let l := j.2.2.2.1.val
  match j.2.2.2.2 with
  | Sum.inl i => -LaggedSchedule.d i.val * min l m
  | Sum.inr h => signedQ ((LaggedSchedule.opponents[h.val]!.d:ℝ)/Q) ((nu h.val:ℝ)/Q) m l

private theorem latePrefix_short (j k : ℕ) (i : Fin 193) :
    laggedShortPrefix 192 (latePrefix j k i) :=
  ⟨j,k,i,Nat.le_of_lt_succ i.isLt,rfl⟩

private theorem lateIndex_measurable {n : ℕ} (j : LateIndex n) :
    Measurable (lateIndexIncrement j) := by
  unfold lateIndexIncrement
  split <;> exact laggedSlopeIncrement_measurable _ _ _ _

set_option maxHeartbeats 1200000 in
theorem laggedLate_exceptional_of_space (hsp : LaggedLateSpaceBound) :
    ∃ (C H : ℝ) (d : ℕ), 0 ≤ C ∧ 0 ≤ H ∧ ∀ (n : ℕ) (w : ℝ), 1 ≤ w →
      ∃ bad : Set ℝ, MeasurableSet bad ∧
        laggedSlopeMeasure.real bad ≤ H*((n:ℝ)+1)^d*Real.exp (-w) ∧
        ∀ t ∈ Ioc laggedFirstGapLeft laggedFirstGapRight, t ∉ bad → laggedLatePointwise n w t C := by
  classical
  obtain ⟨C,hC,hspace⟩ := hsp
  choose M G hcert using laggedScheduledUpper_cert
  let K := 73*laggedLowerCap
  let Kopp (i : Fin 4) := 73*laggedLowerCap+949*(M i)*laggedLowerCap^2
  let δ (i : Fin 4) := (LaggedSchedule.opponents[i.val]!.d:ℝ)/Q
  let ν (i : Fin 4) := (nu i.val:ℝ)/Q
  let E (i : Fin 4) := Real.exp ((δ i+ν i)/2)
  let A := laggedSlopeEnergyFactor C
  let B := K^2+∑ i : Fin 4, (Kopp i*E i)^2
  let H := A*B
  have hA : 0 ≤ A := (laggedSlopeEnergyFactor_pos hC).le
  have hB : 0 ≤ B := add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have hKO (i : Fin 4) : 0 ≤ Kopp i := by
    have hm := (hcert i (3/4) (by norm_num)).cap_nonneg
    dsimp only [Kopp]
    positivity
  have hsum (i : Fin 4) : (Kopp i*E i)^2 ≤ B :=
    (single_le_sum (f:=fun i : Fin 4 => (Kopp i*E i)^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans
      (le_add_of_nonneg_left (sq_nonneg K))
  have hK : K^2 ≤ B := le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨1,193*197*H,3,zero_le_one,by unfold H; positivity,?_⟩
  intro n w hw
  have hL (j : LateIndex n) :
      Integrable (fun t => lateIndexIncrement j t ^ 2) laggedSlopeMeasure ∧
      (∫ t, lateIndexIncrement j t ^ 2 ∂laggedSlopeMeasure) ≤ H*Real.exp (2*lateIndexQ j) := by
    let P := lateIndexPrefix j
    let l := j.2.2.2.1.val
    have hp : ∀ h ∈ P, 0 ≤ h ∧ h ≤ 192 :=
      laggedShortPrefix_positive le_rfl (latePrefix_short j.1 j.2.1 j.2.2.1)
    cases hj : j.2.2.2.2 with
    | inl i =>
      let b := min l P.length
      have hi : i.val ≤ 192 := Nat.le_of_lt_succ i.isLt
      have hk : 0 ≤ K := by dsimp [K]; positivity
      have hh := laggedSlope_square_decay hC hspace P P (i.val:ℝ) b hk
        (d_pos_and_le_decay hi).2 (min_le_right _ _)
        (fun hsub hlen z hz => laggedLate_active_positive P hp hsub hlen z hz)
      simp only [lateIndexIncrement, lateIndexQ, hj]
      change Integrable (fun t => laggedSlopeIncrement P P (i.val:ℝ) b t^2) laggedSlopeMeasure ∧
        (∫ t, laggedSlopeIncrement P P (i.val:ℝ) b t^2 ∂laggedSlopeMeasure) ≤
          H*Real.exp (2*(-LaggedSchedule.d i.val*b))
      refine ⟨hh.1,hh.2.trans ?_⟩
      have he : -2*LaggedSchedule.d i.val*b = 2*(-LaggedSchedule.d i.val*b) := by ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK hA) (Real.exp_pos _).le
    | inr i =>
      let b := min l ((P.length+l)/2)
      let r := l-b
      let a := -(magnitude i.val:ℝ)
      let R := P++List.replicate r a
      have hb : b ≤ R.length := by
        rw [List.length_append, List.length_replicate]
        exact balancedHistory_halftime.1
      have hk : 0 ≤ Kopp i*Real.exp (ν i*r) := mul_nonneg (hKO i) (Real.exp_pos _).le
      have hh := laggedSlope_square_decay hC hspace P R a b hk
        (opponent_enclosures i).2.2 hb
        (fun hsub hlen z hz => laggedLate_active_signed (hcert i) P hp r hsub hlen z hz)
      simp only [lateIndexIncrement, lateIndexQ, hj]
      change Integrable (fun t => laggedSlopeIncrement P R a b t^2) laggedSlopeMeasure ∧
        (∫ t, laggedSlopeIncrement P R a b t^2 ∂laggedSlopeMeasure) ≤
          H*Real.exp (2*signedQ (δ i) (ν i) P.length l)
      refine ⟨hh.1,hh.2.trans ?_⟩
      let q := signedQ (δ i) (ν i) P.length l
      have hdn : 0 ≤ δ i+ν i := by dsimp [δ,ν]; positivity
      have he := signedReblock_exponent hdn P.length l
      change ν i*(r:ℝ)-δ i*b ≤ (δ i+ν i)/2+q at he
      have he' : 2*(ν i*(r:ℝ)-δ i*b) ≤ 2*((δ i+ν i)/2)+2*q := by linarith only [he]
      change A*(Kopp i*Real.exp (ν i*r))^2*Real.exp (-2*δ i*b) ≤ H*Real.exp (2*q)
      calc
        _ = (A*(Kopp i)^2)*Real.exp (2*(ν i*(r:ℝ)-δ i*b)) := by
          have he₂ : (Real.exp (ν i*(r:ℝ)))^2 * Real.exp (-2*δ i*b) =
              Real.exp (2*(ν i*(r:ℝ)-δ i*b)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            congr 1
            simp only [Nat.cast_ofNat]
            ring
          rw [mul_pow, ← he₂]
          ring
        _ ≤ (A*(Kopp i)^2)*Real.exp (2*((δ i+ν i)/2)+2*q) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he') (mul_nonneg hA (sq_nonneg _))
        _ = (A*(Kopp i*E i)^2)*Real.exp (2*q) := by
          rw [Real.exp_add, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.exp_nat_mul, mul_pow]
          unfold E
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsum i) hA) (Real.exp_pos _).le
  obtain ⟨bad,hbad,hmeasure,houtside⟩ := laggedLate_measurable_family (w:=w)
    (fun j : LateIndex n => lateIndex_measurable j) (fun j => (hL j).1) (fun j => (hL j).2)
  refine ⟨bad,hbad,hmeasure.trans_eq ?_,?_⟩
  · simp only [LateIndex, Fintype.card_prod, Fintype.card_fin, Fintype.card_sum]
    push_cast
    ring
  · intro t ht hgood
    constructor
    · intro i hi P l hp hm hn hl
      obtain ⟨j,k,v,hv,rfl⟩ := hp
      have hn' : j+k+l+1 ≤ n := by simpa using hn
      let idx : LateIndex n := ⟨⟨j,by omega⟩,⟨k,by omega⟩,⟨v,by omega⟩,
        ⟨l,by omega⟩,Sum.inl ⟨i,by omega⟩⟩
      have h := houtside t hgood idx
      change |laggedSlopeIncrement (latePrefix j k v) (latePrefix j k v) i
        (min l (latePrefix j k v).length) t| ≤
        Real.exp (w/2+(-LaggedSchedule.d i*min l (latePrefix j k v).length)) at h
      change l ≤ (latePrefix j k v).length at hl
      rw [min_eq_left hl,laggedSlopeIncrement_eq_short] at h
      simpa only [one_mul,sub_eq_add_neg,neg_mul,latePrefix] using h
    · intro i P l hp hm hn
      obtain ⟨j,k,v,hv,rfl⟩ := hp
      have hn' : j+k+l+1 ≤ n := by simpa using hn
      let idx : LateIndex n := ⟨⟨j,by omega⟩,⟨k,by omega⟩,⟨v,by omega⟩,
        ⟨l,by omega⟩,Sum.inr i⟩
      let P := latePrefix j k v
      let b := min l ((P.length+l)/2)
      let a := -(magnitude i.val:ℝ)
      have h := houtside t hgood idx
      change |laggedSlopeIncrement P (P++List.replicate (l-b) a) a b t| ≤
        Real.exp (w/2+signedQ (δ i) (ν i) P.length l) at h
      rw [laggedSlopeIncrement_eq, Nat.sub_add_cancel (show b ≤ l from min_le_left _ _), signedQ_threshold] at h
      simpa only [one_mul,P,latePrefix,a,δ,ν] using h

end Favard
