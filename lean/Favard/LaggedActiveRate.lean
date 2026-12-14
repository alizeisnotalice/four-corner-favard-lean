import Favard.LaggedActiveBound
import Favard.LaggedFlatBridge

/-! Converting the last-visit sum into a uniform lower-test comparison. -/

noncomputable section
open Set
namespace Favard

def laggedFlatDecay : ℝ := Real.exp (-(91/10000:ℝ))

def laggedLowerWeight (h : ℝ) : ℝ :=
  ((1/2:ℝ)^(h/192)/laggedTiltZ h)*laggedFlatDecay

def laggedLowerProduct (P : List ℝ) : ℝ := (P.map laggedLowerWeight).prod

structure LaggedLowerCertificate (U : ℝ) (g : ℝ → ℝ) (c K : ℝ) : Prop where
  inner_pos : 0 < c
  nonneg : ∀ x, 0 ≤ g x
  tent_le : ∀ x, g x ≤ K*tent x
  inner : ∀ x, |x| ≤ 43/50 → c ≤ g x
  flat : ∀ x, |x| ≤ 1 → laggedFlatDecay*g x ≤ laggedTiltedTransfer 0 U g x

theorem LaggedLowerCertificate.support_const {U c K : ℝ} {g : ℝ → ℝ}
    (cert : LaggedLowerCertificate U g c K) : 0 < K := by
  have h := (cert.inner 0 (by norm_num)).trans (cert.tent_le 0)
  exact cert.inner_pos.trans_le (by simpa only [tent,abs_zero,sub_zero,max_eq_left zero_le_one,mul_one] using h)

theorem laggedTent_zero {x : ℝ} (hx : 1 < |x|) : tent x = 0 :=
  max_eq_right (by linarith)

theorem laggedFlatDecay_nonneg : 0 ≤ laggedFlatDecay := (Real.exp_pos _).le

theorem laggedLowerWeight_nonneg (h : ℝ) : 0 ≤ laggedLowerWeight h :=
  mul_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _) (laggedTiltZ_pos h).le)
    laggedFlatDecay_nonneg

theorem laggedLowerProduct_nonneg (P : List ℝ) : 0 ≤ laggedLowerProduct P := by
  induction P with
  | nil => exact zero_le_one
  | cons h P ih => exact mul_nonneg (laggedLowerWeight_nonneg h) ih

theorem laggedLowerWeight_zero : laggedLowerWeight 0 = laggedFlatDecay := by
  norm_num [laggedLowerWeight,laggedTiltZ_eq]

theorem laggedLowerProduct_flat (b : ℕ) :
    laggedLowerProduct (List.replicate b 0) = laggedFlatDecay^b := by
  simp only [laggedLowerProduct, List.map_replicate, List.prod_replicate, laggedLowerWeight_zero]

theorem laggedTiltedTransfer_nonneg (h U : ℝ) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (x : ℝ) :
    0 ≤ laggedTiltedTransfer h U f x :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (laggedTiltProb_pos h i j).le (hf _))

theorem LaggedLowerCertificate.flat_all {U c K : ℝ} {g : ℝ → ℝ} (cert : LaggedLowerCertificate U g c K)
    (x : ℝ) : laggedFlatDecay*g x ≤ laggedTiltedTransfer 0 U g x := by
  by_cases hx : |x| ≤ 1
  · exact cert.flat x hx
  · have hz := laggedTent_zero (lt_of_not_ge hx)
    have hg : g x = 0 := by
      have hc := cert.tent_le x
      rw [hz,mul_zero] at hc
      exact le_antisymm hc (cert.nonneg x)
    rw [hg,mul_zero]
    exact laggedTiltedTransfer_nonneg _ _ cert.nonneg _

theorem LaggedLowerCertificate.op_ge {U c K h : ℝ} {g : ℝ → ℝ}
    (cert : LaggedLowerCertificate U g c K) (hh : 0 ≤ h) (x : ℝ) :
    laggedLowerWeight h*g x ≤ laggedTiltedTransfer h U g x := by
  unfold laggedLowerWeight
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (cert.flat_all x)
    (div_nonneg (Real.rpow_nonneg (by norm_num) _) (laggedTiltZ_pos h).le)).trans
    (laggedTiltedTransfer_ge_flat hh U cert.nonneg x)

theorem LaggedLowerCertificate.transfer_ge {U c K : ℝ} {g : ℝ → ℝ}
    (cert : LaggedLowerCertificate U g c K) (P : List ℝ) (hP : ∀ h ∈ P, 0 ≤ h) (x : ℝ) :
    laggedLowerProduct P*g x ≤ laggedMixedTransfer U P g x := by
  induction P generalizing x with
  | nil => simp [laggedLowerProduct, laggedMixedTransfer]
  | cons h P ih =>
    have hlow := cert.op_ge (hP h (List.mem_cons_self ..)) x
    have hn := laggedLowerProduct_nonneg P
    have he : (fun x => laggedLowerProduct P*g x) ≤ laggedMixedTransfer U P g :=
      fun y => ih (fun k hk => hP k (List.mem_cons_of_mem _ hk)) y
    have hmono := laggedTiltedTransfer_mono h U he x
    dsimp only at hmono
    rw [laggedTiltedTransfer_const_mul] at hmono
    change laggedLowerWeight h*laggedLowerProduct P*g x ≤ laggedTiltedTransfer h U (laggedMixedTransfer U P g) x
    rw [show laggedLowerWeight h*laggedLowerProduct P*g x =
      laggedLowerProduct P*(laggedLowerWeight h*g x) by ring]
    exact (mul_le_mul_of_nonneg_left hlow hn).trans hmono

theorem laggedExtreme_le_lower {h : ℝ} (hh : h ≤ 192) :
    laggedExtremeMass h ≤ (3/5)*laggedLowerWeight h := by
  have hdec : (5/6:ℝ) ≤ laggedFlatDecay := by
    unfold laggedFlatDecay
    linarith only [Real.add_one_le_exp (-(91/10000:ℝ))]
  have hfac : (1/2:ℝ) ≤ (3/5)*laggedFlatDecay := by linarith
  have hn : 0 ≤ (1/2:ℝ)^(h/192)/laggedTiltZ h :=
    div_nonneg (Real.rpow_nonneg (by norm_num) _) (laggedTiltZ_pos _).le
  have he := mul_le_mul_of_nonneg_right hfac hn
  refine (laggedExtremeProb_le hh).trans ?_
  unfold laggedLowerWeight
  nlinarith only [he]

theorem laggedExtremeProduct_le_lower (P : List ℝ) (hP : ∀ h ∈ P, h ≤ 192) :
    laggedExtremeProduct P ≤ (3/5:ℝ)^P.length*laggedLowerProduct P := by
  induction P with
  | nil => norm_num [laggedExtremeProduct, laggedLowerProduct]
  | cons h P ih =>
    have hi := ih (fun k hk => hP k (List.mem_cons_of_mem _ hk))
    have hh := laggedExtreme_le_lower (hP h (List.mem_cons_self ..))
    have hp := mul_le_mul hh hi (laggedExtremeProduct_nonneg P)
      (mul_nonneg (by norm_num) (laggedLowerWeight_nonneg h))
    exact hp.trans_eq (by simp only [laggedLowerProduct, List.map_cons, List.prod_cons,
      List.length_cons, pow_succ]; ring)

theorem LaggedLowerCertificate.visitBound_le {U c K : ℝ} {g : ℝ → ℝ}
    (cert : LaggedLowerCertificate U g c K) (P : List ℝ) (hP : ∀ h ∈ P, 0 ≤ h ∧ h ≤ 192) (x : ℝ) :
    laggedVisitBound U g P x ≤ (73-72*(3/5:ℝ)^P.length)*laggedMixedTransfer U P g x := by
  induction P generalizing x with
  | nil => norm_num [laggedVisitBound, laggedMixedTransfer]
  | cons h P ih =>
    have hH := hP h (List.mem_cons_self ..)
    have hm := laggedExtremeProb_ge hH.1
    have hp := laggedExtremeProduct_le_lower (h::P) (fun k hk => (hP k hk).2)
    have ha : 8*laggedExtremeProduct P ≤ 48*((3/5:ℝ)^(h::P).length)*laggedLowerProduct (h::P) := by
      have hb := mul_le_mul_of_nonneg_right hm.2 (laggedExtremeProduct_nonneg P)
      change laggedExtremeMass h*laggedExtremeProduct P ≤ _ at hp
      change (1/6:ℝ)*laggedExtremeProduct P ≤ laggedExtremeMass h*laggedExtremeProduct P at hb
      linarith only [hp,hb]
    have hb := mul_le_mul_of_nonneg_right ha (cert.nonneg x)
    have hc := mul_le_mul_of_nonneg_left (cert.transfer_ge (h::P) (fun k hk => (hP k hk).1) x)
      (by positivity : 0 ≤ 48*((3/5:ℝ)^(h::P).length))
    have he : laggedVisitBound U g P ≤ fun y => (73-72*(3/5:ℝ)^P.length)*laggedMixedTransfer U P g y :=
      fun y => ih (fun k hk => hP k (List.mem_cons_of_mem _ hk)) y
    have hd := laggedTiltedTransfer_mono h U he x
    dsimp only at hd
    rw [laggedTiltedTransfer_const_mul] at hd
    simp only [laggedVisitBound,laggedMixedTransfer, List.length_cons,pow_succ] at hb hc hd ⊢
    nlinarith only [hb,hc,hd]

theorem LaggedLowerCertificate.visitBound_le_const {U c K : ℝ} {g : ℝ → ℝ}
    (cert : LaggedLowerCertificate U g c K) (P : List ℝ) (hP : ∀ h ∈ P, 0 ≤ h ∧ h ≤ 192) (x : ℝ) :
    laggedVisitBound U g P x ≤ 73*laggedMixedTransfer U P g x := by
  have hn : 0 ≤ laggedMixedTransfer U P g x :=
    (mul_nonneg (laggedLowerProduct_nonneg P) (cert.nonneg x)).trans
      (cert.transfer_ge P (fun k hk => (hP k hk).1) x)
  exact (cert.visitBound_le P hP x).trans
    (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ (3/5:ℝ)^P.length by positivity]) hn)

theorem LaggedLowerCertificate.test_le_tent {U c K : ℝ} {g : ℝ → ℝ}
    (cert : LaggedLowerCertificate U g c K) (P : List ℝ) :
    laggedMixedTest U P g ≤ K*laggedMixedTest U P tent := by
  have hm := laggedMixedTest_mono U P (show g ≤ fun x => K*tent x from cert.tent_le)
  rwa [laggedMixedTest_const_mul] at hm

theorem laggedTent_le_active (B : Set ℝ) (P : List ℝ) {w : ℝ} (hw : w ∈ B) :
    laggedMixedTest (3*w) P tent ≤ laggedActiveMass B P := by
  simpa only [one_mul] using laggedMixedTest_le_active B P hw tent 1
    (fun x hx => (laggedTent_zero hx).le)
    (fun x => max_le (by linarith only [abs_nonneg x]) zero_le_one)

theorem LaggedLowerCertificate.active_le {B : Set ℝ} {w c K : ℝ} {g : ℝ → ℝ}
    (cert : LaggedLowerCertificate (3*w) g c K)
    (hB : ∀ z ∈ B, 3*z ∈ Icc (13821/18432:ℝ) (13827/18432))
    (P : List ℝ) (hP : ∀ h ∈ P, 0 ≤ h ∧ h ≤ 192)
    (hbin : ∀ z ∈ B, |z-w| ≤ 1/((4:ℝ)^P.length*2048)) :
    c*laggedActiveMass B P ≤ 73*laggedMixedTest (3*w) P g := by
  have h := laggedActive_le_visitBound cert.nonneg cert.inner_pos.le cert.inner hB P hbin
  refine h.trans ?_
  rw [← laggedInitialMass_transfer, ← laggedInitialMass_mul]
  exact laggedInitialMass_mono _ (cert.visitBound_le_const P hP)

/-- A comparison at the reference parameter follows by taking a singleton bin. -/
theorem LaggedLowerCertificate.tent_le_test {w c K : ℝ} {g : ℝ → ℝ}
    (cert : LaggedLowerCertificate (3*w) g c K)
    (hw : 3*w ∈ Icc (13821/18432:ℝ) (13827/18432)) (P : List ℝ)
    (hP : ∀ h ∈ P, 0 ≤ h ∧ h ≤ 192) :
    c*laggedMixedTest (3*w) P tent ≤ 73*laggedMixedTest (3*w) P g := by
  refine (mul_le_mul_of_nonneg_left (laggedTent_le_active {w} P (by simp)) cert.inner_pos.le).trans
    (cert.active_le ?_ P hP ?_)
  · intro z hz
    simpa only [mem_singleton_iff.mp hz] using hw
  · intro z hz
    simp only [mem_singleton_iff.mp hz, sub_self, abs_zero]
    positivity

/-- Appending flat pairs transfers the lower rate to the full triangular terminal test. -/
theorem LaggedLowerCertificate.append_flat_lower {w c K : ℝ} {g : ℝ → ℝ}
    (cert : LaggedLowerCertificate (3*w) g c K)
    (hw : 3*w ∈ Icc (13821/18432:ℝ) (13827/18432)) (P : List ℝ)
    (hP : ∀ h ∈ P, 0 ≤ h ∧ h ≤ 192) (b : ℕ) :
    c * (laggedFlatDecay^b * laggedMixedTest (3*w) P tent) ≤
      73*K*laggedMixedTest (3*w) (P ++ List.replicate b 0) tent := by
  have hP' := cert.tent_le_test hw P hP
  have hQ := cert.transfer_ge (List.replicate b 0) (fun h hh => by simpa using (List.eq_of_mem_replicate hh).ge)
  simp only [laggedLowerProduct_flat] at hQ
  have hG := laggedMixedTest_mono (3*w) P
    (show (fun x => laggedFlatDecay^b*g x) ≤ laggedMixedTransfer (3*w) (List.replicate b 0) g from hQ)
  rw [laggedMixedTest_const_mul] at hG
  have he : laggedMixedTest (3*w) P (laggedMixedTransfer (3*w) (List.replicate b 0) g) =
      laggedMixedTest (3*w) (P ++ List.replicate b 0) g := by
    simp only [laggedMixedTest, laggedMixedTransfer_append]
  rw [he] at hG
  have hQ' := cert.test_le_tent (P ++ List.replicate b 0)
  nlinarith only [
    mul_le_mul_of_nonneg_left hP' (pow_nonneg laggedFlatDecay_nonneg b),
    mul_le_mul_of_nonneg_left hG (show 0 ≤ (73:ℝ) by norm_num),
    mul_le_mul_of_nonneg_left hQ' (show 0 ≤ (73:ℝ) by norm_num)]

end Favard
