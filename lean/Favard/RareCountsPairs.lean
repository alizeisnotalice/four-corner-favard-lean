import Favard.RareCountsEndpoint

/-! Ordered pairs of marked words. The two first-divergence orders each have spatial
Jacobian (1/4); the same-child integral has total prefactor one. -/
noncomputable section
open Set MeasureTheory Filter
namespace Favard

theorem measurable_rareCount (mark : Bool) (n : ℕ) :
    Measurable (fun z : ℝ × ℝ => rareCount mark n z.1 z.2) := by
  have htilt : Measurable (fun z : ℝ × ℝ => tilt z.1) := by
    unfold tilt
    fun_prop
  induction n with
  | zero =>
    change Measurable (fun z : ℝ × ℝ => rareBase mark (tilt z.1) z.2)
    let S := {z : ℝ × ℝ | z.2 ∈ rareSet mark (tilt z.1)}
    change Measurable (S.indicator fun _ => (1:ℝ))
    apply measurable_const.indicator
    change MeasurableSet {z : ℝ × ℝ | z.2 ∈ rareSet mark (tilt z.1)}
    cases mark
    · exact measurable_snd measurableSet_Icc
    · change MeasurableSet
        (({z : ℝ × ℝ | 1/2-tilt z.1/2 ≤ z.2} ∩ {z : ℝ × ℝ | z.2 ≤ 1/2+tilt z.1/2}) ∪
         ({z : ℝ × ℝ | 1/4 ≤ z.2} ∩ {z : ℝ × ℝ | z.2 ≤ 1/4+tilt z.1/2}) ∪
         ({z : ℝ × ℝ | 3/4-tilt z.1/2 ≤ z.2} ∩ {z : ℝ × ℝ | z.2 ≤ 3/4}))
      exact (((measurableSet_le (measurable_const.sub (htilt.div_const _)) measurable_snd).inter
          (measurableSet_le measurable_snd (measurable_const.add (htilt.div_const _)))).union
        ((measurableSet_le measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd (measurable_const.add (htilt.div_const _))))).union
        ((measurableSet_le (measurable_const.sub (htilt.div_const _)) measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const))
  | succ n ih =>
    simp only [rareCount_succ, fourCopies]
    have hshift : Measurable (fun z : ℝ × ℝ => normShift z.1) := by
      unfold normShift
      fun_prop
    have h4 : Measurable (fun z : ℝ × ℝ => 4*z.2) := measurable_const.mul measurable_snd
    have h (f : ℝ × ℝ → ℝ) (hf : Measurable f) :
        Measurable (fun z : ℝ × ℝ => rareCount mark n z.1 (f z)) :=
      ih.comp (measurable_fst.prodMk hf)
    exact (((h _ h4).add (h _ (h4.sub hshift))).add
      (h _ (h4.sub (measurable_const.sub hshift)))).add (h _ (h4.sub measurable_const))

private theorem rareCount_mul_integrable (s q : Bool) (n m : ℕ) {t : ℝ}
    (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    Integrable (fun x => rareCount s n t x * rareCount q m t x) :=
  (rareCount_integrable s n t).mul_bdd (rareCount_integrable q m t).aestronglyMeasurable
    (c := 4^m) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (rareCount_nonneg ..)]
      exact (rareCount_le_Z _ _ hl hu _).trans (Z_le_pow ..))

private theorem rareCount_reflect_integrable (s q : Bool) (n m : ℕ) (a : ℝ) {t : ℝ}
    (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    Integrable (fun x => rareCount s n t x * rareCount q m t (a-x)) :=
  (rareCount_integrable s n t).mul_bdd
    ((rareCount_integrable q m t).comp_sub_left a).aestronglyMeasurable
    (c := 4^m) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (rareCount_nonneg ..)]
      exact (rareCount_le_Z _ _ hl hu _).trans (Z_le_pow ..))

def rareCountProduct (s q : Bool) (n m : ℕ) (p : ℝ) :=
  ∫ x, rareCount s n (signedSlope p) x * rareCount q m (signedSlope p) x

private theorem measurable_rare_integral {F : ℝ × ℝ → ℝ} (hF : Measurable F) :
    Measurable (fun p : ℝ => ∫ x : ℝ, F (p,x)) :=
  (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
    (f := F) hF.stronglyMeasurable).measurable

theorem rareCountProduct_measurable (s q : Bool) (n m : ℕ) :
    Measurable (rareCountProduct s q n m) := by
  have hSlope : Measurable signedSlope :=
    (measurable_const.add measurable_id).div (measurable_const.sub measurable_id)
  let D (z : ℝ × ℝ) : ℝ × ℝ := (signedSlope z.1,z.2)
  have hD : Measurable D := by
    have hFst : Measurable (Prod.fst : ℝ × ℝ → ℝ) := measurable_fst
    exact (hSlope.comp hFst).prodMk measurable_snd
  let C (a : Bool) (k : ℕ) (z : ℝ × ℝ) := rareCount a k z.1 z.2
  have hC (a : Bool) (k : ℕ) : Measurable (C a k ∘ D) := (measurable_rareCount a k).comp hD
  let F (z : ℝ × ℝ) := (C s n ∘ D) z * (C q m ∘ D) z
  have hF : Measurable F := (hC s n).mul (hC q m)
  change Measurable (fun p : ℝ => ∫ x : ℝ, F (p,x))
  exact measurable_rare_integral (F := F) hF

theorem rareCountProduct_nonneg (s q : Bool) (n m : ℕ) (p : ℝ) :
    0 ≤ rareCountProduct s q n m p := integral_nonneg (fun _ => mul_nonneg (rareCount_nonneg ..) (rareCount_nonneg ..))

theorem rareCountProduct_Icc_integrable (s q : Bool) (n m : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1/4) :
    IntegrableOn (rareCountProduct s q n m) (Icc a b) := by
  refine Integrable.mono' (integrableOn_const (C := (4:ℝ)^n * 4^m) measure_Icc_lt_top.ne)
    (rareCountProduct_measurable ..).aestronglyMeasurable ?_
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (rareCountProduct_nonneg ..)]
  have ht := signedSlope_spec (ha.trans hp.1) (hp.2.trans hb)
  unfold rareCountProduct
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (0:ℝ) 1)
    (fun x hx => by rw [rareCount_off_unit s n ht.1 ht.2.1 hx, zero_mul])]
  calc
    _ ≤ ∫ _ in Icc (0:ℝ) 1, (4:ℝ)^n * 4^m := by
      apply setIntegral_mono_on (rareCount_mul_integrable s q n m ht.1 ht.2.1).integrableOn
        (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
      intro x _
      exact mul_le_mul ((rareCount_le_Z _ _ ht.1 ht.2.1 _).trans (Z_le_pow ..))
        ((rareCount_le_Z _ _ ht.1 ht.2.1 _).trans (Z_le_pow ..))
        (rareCount_nonneg ..) (by positivity)
    _ = _ := by rw [setIntegral_const,Real.volume_real_Icc]; norm_num

private theorem rareCount_product_fourCopies_ae (s q : Bool) (n m : ℕ) {t : ℝ}
    (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    ∀ᵐ x : ℝ, rareCount s (n+1) t x * rareCount q (m+1) t x =
      fourCopies t (fun y => rareCount s n t y * rareCount q m t y) x +
      rareCount s n t (4*x-(3-normShift t)) * rareCount q m t (4*x-normShift t) +
      rareCount q m t (4*x-(3-normShift t)) * rareCount s n t (4*x-normShift t) := by
  have ht : 0 < 1+t := by linarith
  have h₁ : 1 ≤ normShift t := (le_div_iff₀ ht).mpr (by linarith)
  have h₂ : normShift t ≤ 3/2 := (div_le_iff₀ ht).mpr (by linarith)
  have hleft (a : Bool) (k : ℕ) (y : ℝ) (hy : y < 0) : rareCount a k t y = 0 :=
    rareCount_off_unit a k hl hu (fun hy' => hy.not_ge hy'.1)
  have hright (a : Bool) (k : ℕ) (y : ℝ) (hy : 1 < y) : rareCount a k t y = 0 :=
    rareCount_off_unit a k hl hu (fun hy' => hy.not_ge hy'.2)
  filter_upwards [volume.ae_ne (1/4 : ℝ), volume.ae_ne (3/4 : ℝ)] with x hx hy
  simp only [rareCount_succ, fourCopies]
  rcases lt_or_gt_of_ne hx with hx' | hx'
  · have hA : 4*x-normShift t < 0 := by linarith
    have hB : 4*x-(3-normShift t) < 0 := by linarith
    have hC : 4*x-3 < 0 := by linarith
    simp only [hleft _ _ _ hA,hleft _ _ _ hB,hleft _ _ _ hC,add_zero,zero_mul]
  have hA : 1 < 4*x := by linarith
  simp only [hright _ _ _ hA,zero_add,zero_mul]
  rcases lt_or_gt_of_ne hy with hy' | hy'
  · have hB : 4*x-3 < 0 := by linarith
    simp only [hleft _ _ _ hB,add_zero,zero_mul]
    ring
  · have hB : 1 < 4*x-normShift t := by linarith
    have hC : 1 < 4*x-(3-normShift t) := by linarith
    simp only [hright _ _ _ hB,hright _ _ _ hC,zero_add,zero_mul,add_zero]

/-- Exact decomposition of a product into the common-first-child and the two
ordered middle-child terms. This holds for unequal levels and either marking. -/
theorem rareCountProduct_succ (s q : Bool) (n m : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4) :
    rareCountProduct s q (n+1) (m+1) p = rareCountProduct s q n m p +
      (1/4) * rareEndpoint s q n m p + (1/4) * rareEndpoint q s m n p := by
  let t := signedSlope p
  have ht := signedSlope_spec hp hp'
  let f (a c : Bool) (k l : ℕ) (y : ℝ) :=
    rareCount a k t y * rareCount c l t (4*p-y)
  have hf (a c : Bool) (k l : ℕ) : Integrable (f a c k l) :=
    rareCount_reflect_integrable a c k l _ ht.1 ht.2.1
  have hshift : normShift t = 1+2*p := by
    have hd : 0 < 1+t := by linarith only [ht.1]
    have h : tilt t = p := ht.2.2
    unfold tilt at h
    have hh := (div_eq_iff hd.ne').mp h
    apply (div_eq_iff hd.ne').mpr
    nlinarith only [hh]
  have hcross (a c : Bool) (k l : ℕ) (x : ℝ) :
      rareCount a k t (4*x-(3-normShift t)) * rareCount c l t (4*x-normShift t) =
      f a c k l (4*x-(3-normShift t)) := by
    unfold f
    rw [show 4*p-(4*x-(3-normShift t)) = 1-(4*x-normShift t) by linarith only [hshift],
      rareCount_reflect]
  have hI (a c : Bool) (k l : ℕ) :
      (∫ x, f a c k l (4*x-(3-normShift t))) = (1/4) * rareEndpoint a c k l p := by
    have hclip : rareEndpoint a c k l p = ∫ y, f a c k l y := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rcases not_and_or.mp (show ¬(0 ≤ x ∧ x ≤ 4*p) from hx) with hx | hx
      · simp only [rareCount_off_unit a k ht.1 ht.2.1 (fun h => hx h.1), zero_mul]
      · simp only [rareCount_off_unit c l ht.1 ht.2.1
          (fun h => hx (sub_nonneg.mp h.1)), mul_zero]
    rw [Measure.integral_comp_mul_left (fun y => f a c k l (y-(3-normShift t))) 4,
      integral_sub_right_eq_self, ← hclip]
    norm_num
  have ha (a c : Bool) (k l : ℕ) : Integrable (fun x => f a c k l (4*x-(3-normShift t))) :=
    ((hf a c k l).comp_sub_right (3-normShift t)).comp_mul_left' (by norm_num)
  let g0 := fourCopies t (fun y => rareCount s n t y * rareCount q m t y)
  let g1 : ℝ → ℝ := fun x => f s q n m (4*x-(3-normShift t))
  let g2 : ℝ → ℝ := fun x => f q s m n (4*x-(3-normShift t))
  have hsame : Integrable (fun y => rareCount s n t y * rareCount q m t y) :=
    rareCount_mul_integrable s q n m ht.1 ht.2.1
  have h0 : Integrable g0 := integrable_fourCopies hsame t
  have h1 : Integrable g1 := ha s q n m
  have h2 : Integrable g2 := ha q s m n
  have he : (fun x => rareCount s (n+1) t x * rareCount q (m+1) t x) =ᵐ[volume]
      (g0+g1+g2) := by
    filter_upwards [rareCount_product_fourCopies_ae s q n m ht.1 ht.2.1] with x hx
    exact hx.trans (by
      simp only [Pi.add_apply,g0,g1,g2]
      rw [hcross s q n m, hcross q s m n])
  unfold rareCountProduct
  rw [integral_congr_ae he]
  simp only [Pi.add_apply]
  have h01 : Integrable (fun x => g0 x+g1 x) := h0.add h1
  rw [integral_add h01 h2, integral_add h0 h1]
  dsimp only [g0,g1,g2]
  rw [integral_fourCopies hsame, hI, hI]

def rareCountFactorial (mark : Bool) (n : ℕ) (p : ℝ) :=
  ∫ x, rareCount mark n (signedSlope p) x * (rareCount mark n (signedSlope p) x - 1)

theorem rareCountFactorial_hull (mark : Bool) (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4) :
    rareCountFactorial mark n p = ∫ x in Icc (0:ℝ) 1,
      rareCount mark n (signedSlope p) x * (rareCount mark n (signedSlope p) x - 1) := by
  have ht := signedSlope_spec hp hp'
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [rareCount_off_unit mark n ht.1 ht.2.1 hx,zero_mul]


private theorem rareCountFactorial_eq (mark : Bool) (n : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1/4) :
    rareCountFactorial mark n p = rareCountProduct mark mark n n p - (if mark then 2*p else 1) := by
  have ht := signedSlope_spec hp hp'
  unfold rareCountFactorial rareCountProduct
  simp_rw [mul_sub,mul_one]
  rw [integral_sub (rareCount_mul_integrable mark mark n n ht.1 ht.2.1) (rareCount_integrable ..)]
  cases mark
  · rw [rareCount_false, integral_Z]
    rfl
  · rw [integral_rareCount_true n ht.1 ht.2.1, ht.2.2]
    rfl

theorem rareCountFactorial_Icc_integrable (mark : Bool) (n : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1/4) :
    IntegrableOn (rareCountFactorial mark n) (Icc a b) := by
  let g (p : ℝ) := if mark then 2*p else 1
  have hg : IntegrableOn g (Icc a b) := by
    cases mark
    · exact integrableOn_const measure_Icc_lt_top.ne
    · apply Continuous.integrableOn_Icc
      dsimp [g]
      fun_prop
  refine ((rareCountProduct_Icc_integrable mark mark n n ha hb).sub hg).congr ?_
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards with p hp
  exact (rareCountFactorial_eq mark n (ha.trans hp.1) (hp.2.trans hb)).symm

private theorem rareCountFactorial_shell_integrable (mark : Bool) (n : ℕ) {b : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1/8) :
    IntegrableOn (rareCountFactorial mark n) (Icc b (2*b)) :=
  rareCountFactorial_Icc_integrable mark n hb (by linarith only [hb'])

theorem rareCountFactorial_nonneg (mark : Bool) (n : ℕ) (p : ℝ) :
    0 ≤ rareCountFactorial mark n p := integral_nonneg fun _ => rareCount_factorial_nonneg ..

theorem rareCountFactorial_zero (mark : Bool) (p : ℝ) : rareCountFactorial mark 0 p = 0 := by
  unfold rareCountFactorial
  have hz (x : ℝ) : rareCount mark 0 (signedSlope p) x * (rareCount mark 0 (signedSlope p) x - 1) = 0 := by
    change rareBase mark (tilt (signedSlope p)) x * (rareBase mark (tilt (signedSlope p)) x - 1) = 0
    unfold rareBase
    by_cases h : x ∈ rareSet mark (tilt (signedSlope p)) <;> simp [h]
  simp only [hz,integral_zero]

theorem rareCountFactorial_succ (mark : Bool) (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4) :
    rareCountFactorial mark (n+1) p = rareCountFactorial mark n p + (1/2) * rareEndpoint mark mark n n p := by
  rw [rareCountFactorial_eq mark (n+1) hp hp', rareCountFactorial_eq mark n hp hp',
    rareCountProduct_succ mark mark n n hp hp']
  ring

theorem rareEndpoint_same_shell_integrable (mark : Bool) (n : ℕ) {b : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1/8) :
    IntegrableOn (rareEndpoint mark mark n n) (Icc b (2*b)) := by
  refine (((rareCountFactorial_shell_integrable mark (n+1) hb hb').sub
      (rareCountFactorial_shell_integrable mark n hb hb')).const_mul 2).congr ?_
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards with p hp
  have h := rareCountFactorial_succ mark n (hb.trans hp.1) (by linarith only [hp.2,hb'])
  change 2 * (rareCountFactorial mark (n+1) p - rareCountFactorial mark n p) = _
  linarith

/-- The unnormalized angular integral of the number of ordered distinct marked pairs. -/
theorem rareCount_two_changes_shell (n : ℕ) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/8) :
    (∫ p in Icc b (2*b), rareCountFactorial true n p) ≤ 31752 * n * b^4 := by
  induction n with
  | zero => simp only [rareCountFactorial_zero,integral_zero,Nat.cast_zero,mul_zero,zero_mul,le_refl]
  | succ n ih =>
    have h : rareCountFactorial true (n+1) =ᵐ[volume.restrict (Icc b (2*b))]
        fun p => rareCountFactorial true n p + (1/2) * rareEndpoint true true n n p := by
      apply (ae_restrict_iff' measurableSet_Icc).mpr
      filter_upwards with p hp
      exact rareCountFactorial_succ true n (hb.le.trans hp.1) (by linarith only [hp.2,hb'])
    rw [integral_congr_ae h, integral_add (rareCountFactorial_shell_integrable true n hb.le hb')
      ((rareEndpoint_same_shell_integrable true n hb.le hb').const_mul _), integral_const_mul]
    push_cast
    linarith only [ih,rareEndpoint_two_changes n n hb hb']

/-- The spatial hull has volume one and the angular shell is averaged by b. -/
theorem rareCount_two_changes_shell_average (n : ℕ) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/8) :
    (∫ p in Icc b (2*b), ∫ x in Icc (0:ℝ) 1,
      rareCount true n (signedSlope p) x * (rareCount true n (signedSlope p) x - 1)) / b
      ≤ 31752 * n * b^3 := by
  have he : (fun p => ∫ x in Icc (0:ℝ) 1,
      rareCount true n (signedSlope p) x * (rareCount true n (signedSlope p) x - 1))
      =ᵐ[volume.restrict (Icc b (2*b))] rareCountFactorial true n := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards with p hp
    exact (rareCountFactorial_hull true n (hb.le.trans hp.1) (by linarith only [hp.2,hb'])).symm
  rw [integral_congr_ae he, div_le_iff₀ hb]
  convert rareCount_two_changes_shell n hb hb' using 1
  ring


theorem rareCount_two_changes_dyadic (n m : ℕ) {b : ℝ} (hb : 0 < b)
    (hb' : (2:ℝ)^m*b ≤ 1/4) :
    (∫ p in Icc b ((2:ℝ)^m*b), rareCountFactorial true n p) ≤
      31752 * n * b^4 * (((16:ℝ)^m-1)/15) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let c := (2:ℝ)^m*b
    have hc : 0 < c := by dsimp [c]; positivity
    have hbc : b ≤ c := by
      exact le_mul_of_one_le_left hb.le (one_le_pow₀ (by norm_num))
    have h : (2:ℝ)^(m+1)*b = 2*c := by dsimp [c]; rw [pow_succ]; ring
    rw [h] at hb' ⊢
    have hc' : c ≤ 1/8 := by linarith only [hb']
    have hc'' : c ≤ 1/4 := by linarith only [hc']
    have hcc : c ≤ 2*c := by linarith only [hc]
    have hbc' : b ≤ 2*c := hbc.trans hcc
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hbc).mpr
      (rareCountFactorial_Icc_integrable true n hb.le hc'')
    have hj := (intervalIntegrable_iff_integrableOn_Icc_of_le hcc).mpr
      (rareCountFactorial_Icc_integrable true n hc.le hb')
    have hconcat := intervalIntegral.integral_add_adjacent_intervals hi hj
    rw [intervalIntegral.integral_of_le hbc,intervalIntegral.integral_of_le hcc,
      intervalIntegral.integral_of_le hbc', ← integral_Icc_eq_integral_Ioc,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at hconcat
    rw [← hconcat]
    refine (add_le_add (ih hc'') (rareCount_two_changes_shell n hc hc')).trans_eq ?_
    have hpow : c^4 = (16:ℝ)^m*b^4 := by
      unfold c
      rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    rw [hpow,pow_succ]
    ring

/-- The enlarged shell used by the smooth majorant in the signed triple argument. -/
theorem rareCount_two_changes_enlarged_shell (n : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/32) :
    (∫ p in Icc (3*a/20) (3*a), rareCountFactorial true n p) ≤ 2000000 * n * a^4 := by
  have hb : 0 < 3*a/20 := by positivity
  have hb' : (2:ℝ)^5*(3*a/20) ≤ 1/4 := by norm_num; linarith only [ha']
  have hs : Icc (3*a/20) (3*a) ⊆ Icc (3*a/20) ((2:ℝ)^5*(3*a/20)) :=
    Icc_subset_Icc le_rfl (by norm_num; linarith only [ha])
  calc
    _ ≤ ∫ p in Icc (3*a/20) ((2:ℝ)^5*(3*a/20)), rareCountFactorial true n p := by
      apply setIntegral_mono_set (rareCountFactorial_Icc_integrable true n hb.le hb')
        (Eventually.of_forall fun p => rareCountFactorial_nonneg true n p)
      exact Eventually.of_forall hs
    _ ≤ _ := (rareCount_two_changes_dyadic n 5 hb hb').trans (by
      norm_num
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (pow_nonneg ha.le 4)])

/-- The pair mass in the angular coordinate z = t/(1+t), including its Jacobian. -/
theorem rareCount_two_changes_z_shell (n : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/32) :
    (∫ z in Icc (1/3+a/10) (1/3+2*a), rareCountFactorial true n ((3*z-1)/2)) ≤
      (2/3) * (2000000 * n * a^4) := by
  have horder : (1:ℝ)/3+a/10 ≤ 1/3+2*a := by linarith only [ha]
  have horder' : 3*a/20 ≤ 3*a := by linarith only [ha]
  simp_rw [show ∀ z : ℝ, (3*z-1)/2 = (3/2)*z-1/2 from fun _ => by ring]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le horder,
    intervalIntegral.integral_comp_mul_sub _ (by norm_num : (3/2:ℝ) ≠ 0),
    show (3/2:ℝ)*(1/3+a/10)-1/2 = 3*a/20 by ring,
    show (3/2:ℝ)*(1/3+2*a)-1/2 = 3*a by ring,
    intervalIntegral.integral_of_le horder', ← integral_Icc_eq_integral_Ioc, smul_eq_mul,
    show (3/2:ℝ)⁻¹ = 2/3 by norm_num]
  exact mul_le_mul_of_nonneg_left (rareCount_two_changes_enlarged_shell n ha ha') (by norm_num : 0 ≤ (2/3:ℝ))

/-- Weighted pair area on the enlarged signed-triple shell. The bound includes
the original (a^{-1}) factor from the angular weight. -/
theorem rareCount_two_changes_z_weighted (n : ℕ) {a M : ℝ} (ha : 0 < a)
    (ha' : a ≤ 1/32) (hM : 0 ≤ M) {w : ℝ → ℝ}
    (hw : ∀ z ∈ Icc (1/3+a/10) (1/3+2*a), 0 ≤ w z ∧ w z ≤ M/a) :
    (∫ z in Icc (1/3+a/10) (1/3+2*a), w z * rareCountFactorial true n ((3*z-1)/2)) ≤
      (2/3) * (2000000 * M * n * a^3) := by
  let F := rareCountFactorial true n
  let G (p : ℝ) := w ((2*p+1)/3) * F p
  have hchange (z : ℝ) : w z * F ((3*z-1)/2) = G ((3/2)*z-1/2) := by
    dsimp [G]
    rw [show (2*((3/2)*z-1/2)+1)/3 = z by ring,show (3/2)*z-1/2 = (3*z-1)/2 by ring]
  have horder : (1:ℝ)/3+a/10 ≤ 1/3+2*a := by linarith only [ha]
  have horder' : 3*a/20 ≤ 3*a := by linarith only [ha]
  change (∫ z in Icc (1/3+a/10) (1/3+2*a), w z * F ((3*z-1)/2)) ≤ _
  simp_rw [hchange]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le horder,
    intervalIntegral.integral_comp_mul_sub _ (by norm_num : (3/2:ℝ) ≠ 0),
    show (3/2:ℝ)*(1/3+a/10)-1/2 = 3*a/20 by ring,
    show (3/2:ℝ)*(1/3+2*a)-1/2 = 3*a by ring,
    intervalIntegral.integral_of_le horder', ← integral_Icc_eq_integral_Ioc,smul_eq_mul,
    show (3/2:ℝ)⁻¹ = 2/3 by norm_num]
  have hw' (p : ℝ) (hp : p ∈ Icc (3*a/20) (3*a)) :
      0 ≤ w ((2*p+1)/3) ∧ w ((2*p+1)/3) ≤ M/a :=
    hw _ ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
  have hF : IntegrableOn F (Icc (3*a/20) (3*a)) :=
    rareCountFactorial_Icc_integrable _ _ (by positivity) (by linarith only [ha'])
  have hG : (∫ p in Icc (3*a/20) (3*a), G p) ≤ (M/a) * ∫ p in Icc (3*a/20) (3*a), F p := by
    rw [← integral_const_mul]
    refine setIntegral_mono_of_nonneg
      (fun p hp => mul_nonneg (hw' p hp).1 (rareCountFactorial_nonneg true n p))
      (fun p hp => mul_le_mul_of_nonneg_right (hw' p hp).2 (rareCountFactorial_nonneg true n p))
      (hF.const_mul _)
  calc
    _ ≤ (2/3) * ((M/a) * ∫ p in Icc (3*a/20) (3*a), F p) :=
      mul_le_mul_of_nonneg_left hG (by norm_num)
    _ ≤ (2/3) * ((M/a) * (2000000*n*a^4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (rareCount_two_changes_enlarged_shell n ha ha') (div_nonneg hM ha.le)) (by norm_num)
    _ = _ := by field_simp [ha.ne']

/-- Exact replacement of the symmetric closed representative by the original
birth and death indicators in the ordered pair mass. -/
theorem rareCountFactorial_eq_actual (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4) :
    rareCountFactorial true n p = ∫ x, (changeBirths n (signedSlope p) x + changeDeaths n (signedSlope p) x) *
      (changeBirths n (signedSlope p) x + changeDeaths n (signedSlope p) x - 1) := by
  have ht := signedSlope_spec hp hp'
  apply integral_congr_ae
  filter_upwards [rareCount_eq_changes n ht.1 ht.2.1] with x hx
  rw [hx]

theorem rareCount_two_changes_z_actual (n : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/32) :
    (∫ z in Icc (1/3+a/10) (1/3+2*a),
      ∫ x, (changeBirths n (z/(1-z)) x + changeDeaths n (z/(1-z)) x) *
        (changeBirths n (z/(1-z)) x + changeDeaths n (z/(1-z)) x - 1)) ≤
      (2/3) * (2000000 * n * a^4) := by
  let J (z x : ℝ) := changeBirths n (z/(1-z)) x + changeDeaths n (z/(1-z)) x
  change (∫ z in Icc (1/3+a/10) (1/3+2*a), ∫ x, J z x * (J z x-1)) ≤ _
  have he : (fun z => ∫ x, J z x * (J z x-1))
    =ᵐ[volume.restrict (Icc (1/3+a/10) (1/3+2*a))] fun z => rareCountFactorial true n ((3*z-1)/2) := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards with z hz
    have hz₀ : 0 ≤ (3*z-1)/2 := by linarith only [hz.1,ha]
    have hz₁ : (3*z-1)/2 ≤ 1/4 := by linarith only [hz.2,ha']
    have hd : 0 < 1-z := by linarith only [hz.2,ha']
    have hdz : 0 < 1-(3*z-1)/2 := by linarith only [hz₁]
    have hs : signedSlope ((3*z-1)/2) = z/(1-z) := by
      unfold signedSlope
      rw [show (1/2:ℝ)+(3*z-1)/2 = (3/2)*z by ring,
        show 1-(3*z-1)/2 = (3/2)*(1-z) by ring]
      field_simp [hd.ne']
    unfold J
    simpa only [hs] using (rareCountFactorial_eq_actual n hz₀ hz₁).symm
  rw [integral_congr_ae he]
  exact rareCount_two_changes_z_shell n ha ha'

end Favard
