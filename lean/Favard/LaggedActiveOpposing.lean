import Favard.LaggedActiveRate

/-! Absolute growth in the active mass on appending one opposing law. -/

noncomputable section
open Set
namespace Favard

theorem laggedTiltedTransfer_add (h U : ℝ) (f g : ℝ → ℝ) :
    laggedTiltedTransfer h U (fun x => f x+g x) =
      fun x => laggedTiltedTransfer h U f x + laggedTiltedTransfer h U g x := by
  funext x
  simp only [laggedTiltedTransfer, mul_add, Finset.sum_add_distrib]

theorem laggedMixedTransfer_nonneg (U : ℝ) (P : List ℝ) {g : ℝ → ℝ}
    (hg : ∀ x, 0 ≤ g x) (x : ℝ) : 0 ≤ laggedMixedTransfer U P g x := by
  induction P generalizing x with
  | nil => exact hg x
  | cons h P ih => exact laggedTiltedTransfer_nonneg h U ih x

theorem laggedMixedTest_nonneg (U : ℝ) (P : List ℝ) {g : ℝ → ℝ}
    (hg : ∀ x, 0 ≤ g x) : 0 ≤ laggedMixedTest U P g := by
  rw [← laggedInitialMass_transfer]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => laggedMixedTransfer_nonneg U P hg _)

theorem laggedVisitBound_nonneg (U : ℝ) (P : List ℝ) {g : ℝ → ℝ}
    (hg : ∀ x, 0 ≤ g x) (x : ℝ) : 0 ≤ laggedVisitBound U g P x := by
  induction P generalizing x with
  | nil => exact hg x
  | cons h P ih =>
    exact add_nonneg (mul_nonneg
      (mul_nonneg (by norm_num : 0 ≤ (8:ℝ)) (laggedExtremeProduct_nonneg P)) (hg x))
      (laggedTiltedTransfer_nonneg h U ih x)

theorem laggedVisitBound_append (U : ℝ) (P Q : List ℝ) {g : ℝ → ℝ}
    (hg : ∀ x, 0 ≤ g x) (x : ℝ) :
    laggedVisitBound U g (P++Q) x ≤ laggedExtremeProduct Q*laggedVisitBound U g P x +
      laggedMixedTransfer U P (laggedVisitBound U g Q) x := by
  induction P generalizing x with
  | nil =>
    exact le_add_of_nonneg_left (mul_nonneg (laggedExtremeProduct_nonneg Q) (hg x))
  | cons h P ih =>
    have he : laggedVisitBound U g (P++Q) ≤ fun y => laggedExtremeProduct Q*laggedVisitBound U g P y +
        laggedMixedTransfer U P (laggedVisitBound U g Q) y := ih
    have hh := laggedTiltedTransfer_mono h U he x
    dsimp only at hh
    rw [laggedTiltedTransfer_add, laggedTiltedTransfer_const_mul] at hh
    simp only [List.cons_append,laggedVisitBound,laggedMixedTransfer,laggedExtremeProduct_append]
    linarith only [hh]

structure LaggedUpperCertificate (U h μ : ℝ) (G : ℝ → ℝ) (M : ℝ) : Prop where
  rate : 1 ≤ μ
  positive : ∀ x, |x| ≤ 1 → 1 ≤ G x
  support : ∀ x, 1 < |x| → G x = 0
  cap : ∀ x, G x ≤ M
  op_le : ∀ x, |x| ≤ 1 → laggedTiltedTransfer h U G x ≤ μ*G x

theorem LaggedUpperCertificate.cap_nonneg {U h μ M : ℝ} {G : ℝ → ℝ}
    (cert : LaggedUpperCertificate U h μ G M) : 0 ≤ M :=
  zero_le_one.trans ((cert.positive 0 (by norm_num)).trans (cert.cap 0))

theorem LaggedUpperCertificate.nonneg {U h μ M : ℝ} {G : ℝ → ℝ}
    (cert : LaggedUpperCertificate U h μ G M) (x : ℝ) : 0 ≤ G x := by
  by_cases hx : |x| ≤ 1
  · exact zero_le_one.trans (cert.positive x hx)
  · rw [cert.support x (lt_of_not_ge hx)]

theorem LaggedUpperCertificate.op_all {U h μ M : ℝ} {G : ℝ → ℝ}
    (cert : LaggedUpperCertificate U h μ G M) (hU0 : 0 ≤ U) (hU3 : U ≤ 3) (x : ℝ) :
    laggedTiltedTransfer h U G x ≤ μ*G x := by
  by_cases hx : |x| ≤ 1
  · exact cert.op_le x hx
  · have hx' : 1 < |x| := lt_of_not_ge hx
    have hs (i j : Fin 3) : G (4*x+transferStep i*U+transferStep j*(3-U)) = 0 := by
      apply cert.support
      rw [show 4*x+transferStep i*U+transferStep j*(3-U) =
        4*x+U*laggedDigit (laggedFinLabel i)+(3-U)*laggedDigit (laggedFinLabel j) by
          rw [laggedFinLabel_eq,laggedFinLabel_eq]; ring]
      exact laggedPath_no_return hU0 hU3 hx' (laggedFinLabel i) (laggedFinLabel j)
    simp only [laggedTiltedTransfer, hs,cert.support x hx',mul_zero,Finset.sum_const_zero,le_refl]

theorem LaggedUpperCertificate.lower_test_le {U h μ M c K : ℝ} {G g : ℝ → ℝ}
    (cert : LaggedUpperCertificate U h μ G M) (lo : LaggedLowerCertificate U g c K) (x : ℝ) :
    g x ≤ K*G x := by
  by_cases hx : |x| ≤ 1
  · have ht : tent x ≤ 1 := max_le (by linarith only [abs_nonneg x]) zero_le_one
    exact (lo.tent_le x).trans
      (mul_le_mul_of_nonneg_left (ht.trans (cert.positive x hx)) lo.support_const.le)
  · rw [cert.support _ (lt_of_not_ge hx),mul_zero]
    simpa only [laggedTent_zero (lt_of_not_ge hx),mul_zero] using lo.tent_le x

theorem laggedOpposing_extreme_prod {h : ℝ} (hh : h ≤ 0) (b : ℕ) :
    laggedExtremeProduct (List.replicate b h) ≤ (1/3:ℝ)^b := by
  simp only [laggedExtremeProduct,List.map_replicate,List.prod_replicate]
  have ha : 0 ≤ laggedExtremeMass h := laggedPairWeight_nonneg h (2,2)
  have hb : laggedExtremeMass h ≤ (1/3:ℝ) := (laggedExtremeProb_nonpos hh).2
  exact pow_le_pow_left₀ ha hb b

theorem LaggedUpperCertificate.visitBound_repeat {U h μ M c K : ℝ} {G g : ℝ → ℝ}
    (cert : LaggedUpperCertificate U h μ G M) (lo : LaggedLowerCertificate U g c K)
    (hU0 : 0 ≤ U) (hU3 : U ≤ 3) (hh : h ≤ 0) (b : ℕ) (x : ℝ) :
    laggedVisitBound U g (List.replicate b h) x ≤ (13-12*(1/3:ℝ)^b)*μ^b*(K*G x) := by
  induction b generalizing x with
  | zero =>
    simpa only [List.replicate_zero,laggedVisitBound,pow_zero,mul_one,
      show (13:ℝ)-12=1 by norm_num, one_mul] using cert.lower_test_le lo x
  | succ b ih =>
    have hμ := zero_le_one.trans cert.rate
    have hK : 0 ≤ K*G x := mul_nonneg lo.support_const.le (cert.nonneg x)
    have hpow := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (1/3:ℝ) ≤ 1) (n := b)
    have hc : 0 ≤ (13-12*(1/3:ℝ)^b)*μ^b*K :=
      mul_nonneg (mul_nonneg (by linarith only [hpow]) (pow_nonneg hμ _)) lo.support_const.le
    have h1 := mul_le_mul (laggedOpposing_extreme_prod hh b) (cert.lower_test_le lo x)
      (lo.nonneg x) (show 0 ≤ (1/3:ℝ)^b by positivity)
    have h2 := mul_le_mul_of_nonneg_right
      (show 1 ≤ μ^(b+1) from one_le_pow₀ cert.rate) (mul_nonneg (by positivity : 0 ≤ (1/3:ℝ)^b) hK)
    have h3 : laggedVisitBound U g (List.replicate b h) ≤
        fun y => ((13-12*(1/3:ℝ)^b)*μ^b*K)*G y := by
      intro y
      exact (ih y).trans_eq (by ring)
    have h4 := laggedTiltedTransfer_mono h U h3 x
    dsimp only at h4
    rw [laggedTiltedTransfer_const_mul] at h4
    have h5 := mul_le_mul_of_nonneg_left (cert.op_all hU0 hU3 x) hc
    rw [List.replicate_succ,laggedVisitBound,pow_succ,pow_succ]
    simp only [pow_succ] at h2
    nlinarith only [h1,h2,h4,h5]

theorem LaggedUpperCertificate.visitBound_repeat_const {U h μ M c K : ℝ} {G g : ℝ → ℝ}
    (cert : LaggedUpperCertificate U h μ G M) (lo : LaggedLowerCertificate U g c K)
    (hU0 : 0 ≤ U) (hU3 : U ≤ 3) (hh : h ≤ 0) (b : ℕ) (x : ℝ) :
    laggedVisitBound U g (List.replicate b h) x ≤ 13*μ^b*K*G x := by
  refine (cert.visitBound_repeat lo hU0 hU3 hh b x).trans ?_
  have hl : 13-12*(1/3:ℝ)^b ≤ 13 := by linarith [show 0 ≤ (1/3:ℝ)^b by positivity]
  have hpos : 0 ≤ μ^b*(K*G x) :=
    mul_nonneg (pow_nonneg (zero_le_one.trans cert.rate) _) (mul_nonneg lo.support_const.le (cert.nonneg x))
  linarith only [mul_le_mul_of_nonneg_right hl hpos]

/-- The absolute upper bound on extending a positive prefix with one opposing law. -/
theorem LaggedUpperCertificate.opp_active_le {B : Set ℝ} {w h μ M c K : ℝ} {G g : ℝ → ℝ}
    (cert : LaggedUpperCertificate (3*w) h μ G M) (lo : LaggedLowerCertificate (3*w) g c K)
    (hw : 3*w ∈ Icc (13821/18432:ℝ) (13827/18432))
    (hB : ∀ z ∈ B, 3*z ∈ Icc (13821/18432:ℝ) (13827/18432))
    (hh : h ≤ 0) (P : List ℝ) (hP : ∀ j ∈ P, 0 ≤ j ∧ j ≤ 192) (b : ℕ)
    (hbin : ∀ z ∈ B, |z-w| ≤ 1/((4:ℝ)^(P++List.replicate b h).length*2048)) :
    c^2 * laggedActiveMass B (P++List.replicate b h) ≤
      (73*c*K+949*M*K^2)*μ^b*laggedMixedTest (3*w) P tent := by
  let U := 3*w
  let Q := List.replicate b h
  let VP := laggedVisitBound U g P
  let VQ := laggedVisitBound U g Q
  let J := laggedInitialMass U
  have hμ : 0 ≤ μ^b := pow_nonneg (zero_le_one.trans cert.rate) _
  have hc0 := lo.inner_pos.le
  have hK0 := lo.support_const.le
  have hM0 := cert.cap_nonneg
  have hp := laggedActive_le_visitBound lo.nonneg lo.inner_pos.le lo.inner hB (P++Q) hbin
  have ha := laggedInitialMass_mono U (fun x => laggedVisitBound_append U P Q lo.nonneg x)
  rw [laggedInitialMass_add,laggedInitialMass_mul,laggedInitialMass_transfer] at ha
  have hb := laggedInitialMass_mono U (lo.visitBound_le_const P hP)
  rw [laggedInitialMass_mul,laggedInitialMass_transfer] at hb
  have hc := laggedMixedTest_mono U P
    (cert.visitBound_repeat_const lo (by linarith only [hw.1]) (by linarith only [hw.2]) hh b)
  rw [laggedMixedTest_const_mul] at hc
  have hn : 0 ≤ laggedMixedTest U P g := laggedMixedTest_nonneg U P lo.nonneg
  have hq : laggedExtremeProduct Q ≤ μ^b :=
    (laggedOpposing_extreme_prod hh b).trans
      ((pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (1/3:ℝ) ≤ 1)).trans (one_le_pow₀ cert.rate))
  have hd := mul_le_mul hb hq (laggedExtremeProduct_nonneg Q) (by positivity : 0 ≤ 73*laggedMixedTest U P g)
  have hh' : c*laggedMixedTest U P G ≤ 73*M*laggedMixedTest U P g := by
    have hg := laggedMixedTest_le_active {w} P (w := w) (by simp) G M
      (fun x hx => (cert.support x hx).le) cert.cap
    have hi : c*laggedActiveMass {w} P ≤ 73*laggedMixedTest U P g :=
      lo.active_le (by intro z hz; simpa only [mem_singleton_iff.mp hz] using hw) P hP
        (by intro z hz; simp only [mem_singleton_iff.mp hz,sub_self,abs_zero]; positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hg lo.inner_pos.le,
      mul_le_mul_of_nonneg_left hi cert.cap_nonneg]
  have hcut := lo.test_le_tent P
  change c*laggedActiveMass B (P++Q) ≤ J (laggedVisitBound U g (P++Q)) at hp
  change J (laggedVisitBound U g (P++Q)) ≤ laggedExtremeProduct Q*J VP+laggedMixedTest U P VQ at ha
  change J VP ≤ 73*laggedMixedTest U P g at hb
  change laggedMixedTest U P VQ ≤ 13*μ^b*K*laggedMixedTest U P G at hc
  change c^2*laggedActiveMass B (P++Q) ≤ (73*c*K+949*M*K^2)*μ^b*laggedMixedTest U P tent
  have hfirst : c*laggedActiveMass B (P++Q) ≤
      μ^b*(73*laggedMixedTest U P g + 13*K*laggedMixedTest U P G) := by
    nlinarith only [hp,ha,hc,hd]
  nlinarith only [
    mul_le_mul_of_nonneg_left hfirst lo.inner_pos.le,
    mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ 13*μ^b*K),
    mul_le_mul_of_nonneg_left hcut (by positivity : 0 ≤ μ^b*(73*c+949*M*K))]

end Favard
