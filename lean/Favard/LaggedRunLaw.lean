import Favard.LaggedActiveCertificates
import Favard.LaggedHistoryFirstGap
import Mathlib.Analysis.MeanInequalities

/-! The positive delayed word rates, and Hölder interpolation of their exact laws. -/

noncomputable section
open Set Finset Classical
namespace Favard

def laggedPsi (h : ℝ) : ℝ := Real.log (laggedTiltZ h)
def laggedRunD (P : List ℝ) (t : ℝ) : ℝ := laggedMixedTest (laggedU t) P tent
def laggedRunR (P : List ℝ) (h : ℝ) (b : ℕ) (t : ℝ) : ℝ :=
  laggedRunD (P++List.replicate b h) t / laggedRunD P t

def laggedRunDiscrepancy (i j k a b : ℝ) : ℝ := a*laggedPsi i+b*laggedPsi j-laggedPsi k

theorem laggedRunD_nonneg (P : List ℝ) (t : ℝ) : 0 ≤ laggedRunD P t :=
  laggedMixedTest_nonneg _ _ tent_nonneg

private theorem sum_pos_iff_exists {ι : Type*} [Fintype ι] {f : ι → ℝ} (hf : ∀ d, 0 ≤ f d) :
    0 < ∑ d, f d ↔ ∃ d, 0 < f d := by
  constructor
  · intro hs
    by_contra! h
    exact (not_le_of_gt hs) (Finset.sum_nonpos fun d _ => h d)
  · rintro ⟨d,hd⟩
    exact hd.trans_le (Finset.single_le_sum (fun e _ => hf e) (Finset.mem_univ d))

private theorem laggedTilted_pos_congr (U h k : ℝ) {f g : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 ≤ g x) (he : ∀ x, 0 < f x ↔ 0 < g x) (x : ℝ) :
    0 < laggedTiltedTransfer h U f x ↔ 0 < laggedTiltedTransfer k U g x := by
  have hs (h : ℝ) (g : ℝ → ℝ) (hg : ∀ x, 0 ≤ g x) :
      0 < laggedTiltedTransfer h U g x ↔
        ∃ i j : Fin 3, 0 < g (4*x+transferStep i*U+transferStep j*(3-U)) := by
    rw [laggedTiltedTransfer, mul_pos_iff_of_pos_left (by norm_num : 0 < (4:ℝ))]
    rw [sum_pos_iff_exists (fun i => sum_nonneg fun j _ =>
      mul_nonneg (laggedTiltProb_pos _ _ _).le (hg _))]
    refine exists_congr fun i => ?_
    rw [sum_pos_iff_exists (fun j => mul_nonneg (laggedTiltProb_pos _ _ _).le (hg _))]
    exact exists_congr fun j => mul_pos_iff_of_pos_left (laggedTiltProb_pos h i j)
  simp only [hs h f hf, hs k g hg, he]

private theorem laggedMixedTransfer_pos_congr (U : ℝ) (P Q : List ℝ)
    (hlen : P.length = Q.length) (x : ℝ) :
    0 < laggedMixedTransfer U P tent x ↔ 0 < laggedMixedTransfer U Q tent x := by
  induction P generalizing Q x with
  | nil =>
    have hq : Q = [] := List.length_eq_zero_iff.mp hlen.symm
    subst Q
    rfl
  | cons p P ih =>
    cases Q with
    | nil => simp at hlen
    | cons q Q =>
      apply laggedTilted_pos_congr U p q
        (laggedMixedTransfer_nonneg U P tent_nonneg) (laggedMixedTransfer_nonneg U Q tent_nonneg)
      exact ih Q (by simpa only [List.length_cons, Nat.succ.injEq] using hlen)

theorem laggedRunD_pos (P : List ℝ) {t : ℝ} (ht : t ∈ Icc laggedFirstGapLeft laggedFirstGapRight) :
    0 < laggedRunD P t := by
  let Q := List.replicate P.length (192:ℝ)
  have he : 0 < laggedMixedTest (laggedU t) Q tent := by
    rw [laggedMixedTest_independent]
    exact laggedRate_pos_first_gap _ ht
  have hh (P : List ℝ) : 0 < laggedMixedTest (laggedU t) P tent ↔
      ∃ d : DifferenceDigit, 0 < laggedMixedTransfer (laggedU t) P tent ((5+laggedDigit d)*laggedU t-3) := by
    rw [← laggedInitialMass_transfer,laggedInitialMass,mul_pos_iff_of_pos_left (by norm_num : 0 < (1/16:ℝ))]
    exact sum_pos_iff_exists (fun _ => laggedMixedTransfer_nonneg (laggedU t) P tent_nonneg _)
  obtain ⟨d,hd⟩ := (hh Q).mp he
  exact (hh P).mpr ⟨d,(laggedMixedTransfer_pos_congr (laggedU t) P Q (by simp [Q]) _).mpr hd⟩

theorem laggedRunR_pos (P : List ℝ) (h : ℝ) (b : ℕ) {t : ℝ}
    (ht : t ∈ Icc laggedFirstGapLeft laggedFirstGapRight) :
    0 < laggedRunR P h b t := div_pos (laggedRunD_pos _ ht) (laggedRunD_pos _ ht)

theorem laggedRunD_original (n : ℕ) (t : ℝ) :
    laggedRunD (List.replicate n 192) t = laggedRate n (laggedU t) :=
  laggedMixedTest_independent _ _

theorem laggedRunR_reblock (P : List ℝ) (h : ℝ) (j l : ℕ) {t : ℝ}
    (ht : t ∈ Icc laggedFirstGapLeft laggedFirstGapRight) :
    laggedRunR P h (j+l+1) t / laggedRunR P h (j+l) t =
    laggedRunR (P++List.replicate j h) h (l+1) t /
      laggedRunR (P++List.replicate j h) h l t := by
  unfold laggedRunR
  simp only [show j+l+1 = j+(l+1) by omega, List.replicate_add, List.append_assoc]
  field_simp [(laggedRunD_pos P ht).ne', (laggedRunD_pos (P++List.replicate j h) ht).ne',
    (laggedRunD_pos (P++(List.replicate j h++List.replicate l h)) ht).ne']

private theorem lagged_sum_mix {ι : Type*} [Fintype ι] {f g : ι → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (∑ i, (f i)^a*(g i)^b) ≤ (∑ i, f i)^a*(∑ i, g i)^b := by
  have hab' : (a⁻¹).HolderConjugate (b⁻¹) := Real.holderConjugate_iff.mpr
    ⟨(one_lt_inv₀ ha).mpr (by linarith),by simpa using hab⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s:=univ)
    (f:=fun i => (f i)^a) (g:=fun i => (g i)^b) hab'
    (fun i _ => Real.rpow_nonneg (hf i) _) (fun i _ => Real.rpow_nonneg (hg i) _)
  have hf' (i : ι) : ((f i)^a)^(a⁻¹) = f i := by
    rw [← Real.rpow_mul (hf i),mul_inv_cancel₀ ha.ne',Real.rpow_one]
  have hg' (i : ι) : ((g i)^b)^(b⁻¹) = g i := by
    rw [← Real.rpow_mul (hg i),mul_inv_cancel₀ hb.ne',Real.rpow_one]
  simpa only [hf',hg',one_div,inv_inv] using h

private theorem laggedWeight_mix {i j k a b : ℝ}
    (hab : a+b=1) (hk : k=a*i+b*j) (d : LaggedPair) :
    laggedPairWeight k d = Real.exp (laggedRunDiscrepancy i j k a b) *
       (laggedPairWeight i d)^a * (laggedPairWeight j d)^b := by
  let B := 4*laggedFlatProb d.1 d.2
  let R := laggedIndependentProb d.1 d.2 / laggedFlatProb d.1 d.2
  have hB : 0 < B := mul_pos (by norm_num) (laggedFlatProb_pos _ _)
  have hR : 0 < R := div_pos (laggedIndependentProb_pos _ _) (laggedFlatProb_pos _ _)
  have hform (l : ℝ) : laggedPairWeight l d = B * R^(l/192)*Real.exp (-laggedPsi l) := by
    rw [laggedPairWeight,laggedTiltProb,laggedTiltWeight,laggedPsi,Real.exp_neg,Real.exp_log (laggedTiltZ_pos l)]
    dsimp only [B,R]; ring
  have hpow (l r : ℝ) : (laggedPairWeight l d)^r =
      B^r*R^(l/192*r)*Real.exp (-laggedPsi l*r) := by
    rw [hform,Real.mul_rpow (mul_nonneg hB.le (Real.rpow_nonneg hR.le _)) (Real.exp_pos _).le,
      Real.mul_rpow hB.le (Real.rpow_nonneg hR.le _),← Real.rpow_mul hR.le,← Real.exp_mul]
  rw [hform k,hpow i a,hpow j b]
  rw [show k/192 = i/192*a+j/192*b by rw [hk]; ring,Real.rpow_add hR]
  calc
    B * (R^(i/192*a)*R^(j/192*b))*Real.exp (-laggedPsi k) =
      (B^a*B^b)*(R^(i/192*a)*R^(j/192*b))*
        (Real.exp (laggedRunDiscrepancy i j k a b)*Real.exp (-laggedPsi i*a)*Real.exp (-laggedPsi j*b)) := by
      rw [← Real.rpow_add hB, hab, Real.rpow_one, ← Real.exp_add, ← Real.exp_add]
      congr 1
      unfold laggedRunDiscrepancy
      congr 1
      ring
    _ = _ := by ring

private def laggedMix {α : Type*} (a b : ℝ) (f g : α → ℝ) (x : α) : ℝ := (f x)^a*(g x)^b

private theorem laggedPairMass_mix {i j k a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=1) (hk : k=a*i+b*j)
    {f g : LaggedPair → ℝ} (hf : ∀ d, 0 ≤ f d) (hg : ∀ d, 0 ≤ g d) :
    laggedPairMass k (laggedMix a b f g) ≤
      Real.exp (laggedRunDiscrepancy i j k a b) * (laggedPairMass i f)^a*(laggedPairMass j g)^b := by
  unfold laggedPairMass laggedMix
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (lagged_sum_mix ha hb hab
    (fun d => mul_nonneg (laggedPairWeight_nonneg i d) (hf d))
    (fun d => mul_nonneg (laggedPairWeight_nonneg j d) (hg d))) (Real.exp_pos _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro d _
  rw [laggedWeight_mix hab hk d, Real.mul_rpow (laggedPairWeight_nonneg i d) (hf d),
    Real.mul_rpow (laggedPairWeight_nonneg j d) (hg d)]
  ring_nf
  rfl

private theorem laggedTransfer_mix {i j k a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=1) (hk : k=a*i+b*j) (U : ℝ)
    {f g : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    laggedTiltedTransfer k U (laggedMix a b f g) ≤
      fun x => Real.exp (laggedRunDiscrepancy i j k a b) *
        laggedMix a b (laggedTiltedTransfer i U f) (laggedTiltedTransfer j U g) x := by
  intro x
  let s : LaggedState := fun _ => x
  let z := U/3
  have hz : 3*z = U := by dsimp [z]; ring
  have hh := laggedPairMass_mix ha hb hab hk
    (f := fun d => f (laggedShiftFamily d s z)) (g := fun d => g (laggedShiftFamily d s z))
    (fun _ => hf _) (fun _ => hg _)
  change laggedPairMass k (fun d => laggedMix a b f g (laggedShiftFamily d s z)) ≤ _ at hh
  rw [laggedPairMass_eval,laggedPairMass_eval,laggedPairMass_eval,hz] at hh
  simpa only [laggedMix,mul_assoc,s] using hh

private theorem laggedTransfer_mix_same (U : ℝ) (P : List ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    {f g : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    laggedMixedTransfer U P (laggedMix a b f g) ≤
      laggedMix a b (laggedMixedTransfer U P f) (laggedMixedTransfer U P g) := by
  induction P with
  | nil => exact le_rfl
  | cons h P ih =>
    have hk : h = a*h+b*h := by rw [← add_mul,hab,one_mul]
    have hdisc : laggedRunDiscrepancy h h h a b = 0 := by
      unfold laggedRunDiscrepancy; rw [← add_mul,hab,one_mul,sub_self]
    apply (laggedTiltedTransfer_mono h U ih).trans
    intro x
    simpa only [laggedMixedTransfer,hdisc,Real.exp_zero,one_mul] using laggedTransfer_mix ha hb hab hk U
      (laggedMixedTransfer_nonneg U P hf) (laggedMixedTransfer_nonneg U P hg) x

private theorem laggedTransfer_mix_replicate {i j k a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (hk : k=a*i+b*j)
    (U : ℝ) (n : ℕ) :
    laggedMixedTransfer U (List.replicate n k) tent ≤ fun x =>
      Real.exp (n*laggedRunDiscrepancy i j k a b)*
      laggedMix a b (laggedMixedTransfer U (List.replicate n i) tent)
        (laggedMixedTransfer U (List.replicate n j) tent) x := by
  induction n with
  | zero =>
    intro x
    change tent x ≤ Real.exp (0*_) * ((tent x)^a*(tent x)^b)
    rw [zero_mul,Real.exp_zero,one_mul,← Real.rpow_add_of_nonneg (tent_nonneg _) ha.le hb.le,hab,Real.rpow_one]
  | succ n ih =>
    simp only [List.replicate_succ,laggedMixedTransfer]
    apply (laggedTiltedTransfer_mono k U ih).trans
    dsimp only
    rw [laggedTiltedTransfer_const_mul]
    intro x
    apply (mul_le_mul_of_nonneg_left
      (laggedTransfer_mix ha hb hab hk U
        (laggedMixedTransfer_nonneg U _ tent_nonneg) (laggedMixedTransfer_nonneg U _ tent_nonneg) x)
      (Real.exp_pos _).le).trans
    rw [← mul_assoc,← Real.exp_add, Nat.cast_succ,add_mul,one_mul]

private theorem laggedInitialMass_mix (U : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    {f g : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    laggedInitialMass U (laggedMix a b f g) ≤ (laggedInitialMass U f)^a*(laggedInitialMass U g)^b := by
  unfold laggedInitialMass laggedMix
  have h := mul_le_mul_of_nonneg_left (lagged_sum_mix ha hb hab
    (fun j : DifferenceDigit => hf ((5+laggedDigit j)*U-3))
    (fun j : DifferenceDigit => hg ((5+laggedDigit j)*U-3))) (by norm_num : 0 ≤ (1/16:ℝ))
  refine h.trans_eq ?_
  rw [Real.mul_rpow (by norm_num : 0 ≤ (1/16:ℝ)) (Finset.sum_nonneg (fun _ _ => hf _)),
     Real.mul_rpow (by norm_num : 0 ≤ (1/16:ℝ)) (Finset.sum_nonneg (fun _ _ => hg _))]
  nth_rw 1 [show (1/16:ℝ) = (1/16:ℝ)^a*(1/16:ℝ)^b by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<1/16),hab,Real.rpow_one]]
  ring

theorem laggedRunD_mix {i j k a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (hk : k=a*i+b*j) (P : List ℝ) (n : ℕ) (t : ℝ) :
    laggedRunD (P++List.replicate n k) t ≤ Real.exp (n*laggedRunDiscrepancy i j k a b) *
      (laggedRunD (P++List.replicate n i) t)^a * (laggedRunD (P++List.replicate n j) t)^b := by
  let U := laggedU t
  let f := laggedMixedTransfer U (List.replicate n i) tent
  let g := laggedMixedTransfer U (List.replicate n j) tent
  let c := Real.exp (n*laggedRunDiscrepancy i j k a b)
  have h1 := laggedMixedTransfer_mono U P (laggedTransfer_mix_replicate ha hb hab hk U n)
  rw [laggedMixedTransfer_const_mul] at h1
  have h2 := laggedTransfer_mix_same U P ha hb hab
    (laggedMixedTransfer_nonneg U (List.replicate n i) tent_nonneg)
    (laggedMixedTransfer_nonneg U (List.replicate n j) tent_nonneg)
  have h3 := laggedInitialMass_mix U ha hb hab
    (laggedMixedTransfer_nonneg U P (laggedMixedTransfer_nonneg U (List.replicate n i) tent_nonneg))
    (laggedMixedTransfer_nonneg U P (laggedMixedTransfer_nonneg U (List.replicate n j) tent_nonneg))
  simp only [laggedRunD, ← laggedInitialMass_transfer, laggedMixedTransfer_append]
  change laggedInitialMass U (laggedMixedTransfer U P (laggedMixedTransfer U (List.replicate n k) tent)) ≤
    c*(laggedInitialMass U (laggedMixedTransfer U P f))^a*(laggedInitialMass U (laggedMixedTransfer U P g))^b
  apply (laggedInitialMass_mono U h1).trans
  rw [laggedInitialMass_mul, mul_assoc c]
  exact mul_le_mul_of_nonneg_left ((laggedInitialMass_mono U h2).trans h3) (Real.exp_pos _).le

theorem laggedRunR_mix {i j k a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (hk : k=a*i+b*j) (P : List ℝ) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc laggedFirstGapLeft laggedFirstGapRight) :
    laggedRunR P k n t ≤ Real.exp (n*laggedRunDiscrepancy i j k a b) *
      (laggedRunR P i n t)^a * (laggedRunR P j n t)^b := by
  have hp := laggedRunD_pos P ht
  unfold laggedRunR
  rw [Real.div_rpow (laggedRunD_nonneg _ _) hp.le, Real.div_rpow (laggedRunD_nonneg _ _) hp.le,
    mul_assoc (Real.exp _),div_mul_div_comm,mul_div_assoc',← Real.rpow_add hp,hab,Real.rpow_one]
  simpa only [mul_assoc] using div_le_div_of_nonneg_right (laggedRunD_mix ha hb hab hk P n t) hp.le

theorem laggedRunR_lower_compare {i h k alpha : ℝ}
    (ha : 0 < alpha) (hk : i+alpha*h=(1+alpha)*k)
    (P : List ℝ) (n : ℕ) {t : ℝ} (ht : t ∈ Icc laggedFirstGapLeft laggedFirstGapRight) :
    Real.exp (-(laggedPsi i+alpha*laggedPsi h-(1+alpha)*laggedPsi k)*n) *
      (laggedRunR P k n t)^(1+alpha)/(laggedRunR P h n t)^alpha ≤ laggedRunR P i n t := by
  let A := 1+alpha
  let a := 1/A
  let b := alpha/A
  have hA : 0 < A := by dsimp [A]; linarith
  have ha' : 0 < a := one_div_pos.mpr hA
  have hb' : 0 < b := div_pos ha hA
  have hab : a+b=1 := by dsimp [a,b,A]; field_simp
  have hk' : k=a*i+b*h := by
    dsimp only [a,b]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,one_mul]
    exact (eq_div_iff hA.ne').mpr (by dsimp [A]; linarith only [hk])
  have hmix := laggedRunR_mix ha' hb' hab hk' P n ht
  have hP (j : ℝ) : 0 < laggedRunR P j n t := laggedRunR_pos P j n ht
  have hpow := Real.rpow_le_rpow (hP k).le hmix hA.le
  have h₁ : a*A = 1 := by dsimp [a]; field_simp
  have h₂ : b*A = alpha := by dsimp [b]; field_simp
  have hc : ((n:ℝ)*laggedRunDiscrepancy i h k a b)*A =
      (laggedPsi i+alpha*laggedPsi h-(1+alpha)*laggedPsi k)*n := by
    dsimp [laggedRunDiscrepancy, a, b, A]
    field_simp
  rw [Real.mul_rpow (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hP i).le _))
    (Real.rpow_nonneg (hP h).le _),
    Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg (hP i).le _),
    ← Real.exp_mul, hc, ← Real.rpow_mul (hP i).le, h₁, Real.rpow_one,
    ← Real.rpow_mul (hP h).le, h₂] at hpow
  have hPh : 0 < (laggedRunR P h n t)^alpha := Real.rpow_pos_of_pos (hP h) _
  apply (div_le_iff₀ hPh).mpr
  apply (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le).trans_eq
  rw [show -(laggedPsi i+alpha*laggedPsi h-(1+alpha)*laggedPsi k)*n =
      -((laggedPsi i+alpha*laggedPsi h-(1+alpha)*laggedPsi k)*n) by ring,← mul_assoc,← mul_assoc,
    ← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

/-- Convexity of the logarithmic normalizer, obtained from the exact
finite weights by Hölder. -/
theorem laggedRunDiscrepancy_nonneg {i j k a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (hk : k=a*i+b*j) :
    0 ≤ laggedRunDiscrepancy i j k a b := by
  have h := laggedPairMass_mix ha hb hab hk
    (f := fun _ => (1:ℝ)) (g := fun _ => (1:ℝ)) (fun _ => zero_le_one) (fun _ => zero_le_one)
  have he : laggedMix a b (fun _ : LaggedPair => 1) (fun _ => 1) = fun _ => 1 := by
    funext d
    simp [laggedMix]
  rw [he] at h
  simp only [laggedPairMass_const, mul_one] at h
  rw [mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ) < 4), hab, Real.rpow_one] at h
  exact Real.one_le_exp_iff.mp (by linarith only [h])

end Favard
