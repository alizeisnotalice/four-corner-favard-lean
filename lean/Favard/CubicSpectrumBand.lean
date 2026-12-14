import Favard.CubicSpectrum

/-! Angular cubic estimates for a complete frequency shell. -/
noncomputable section
open MeasureTheory Set
namespace Favard


private theorem rect_integrable {F : ℝ → ℝ → ℝ} (hF : Continuous F.uncurry)
    (a b c d : ℝ) : IntegrableOn F.uncurry (uIoc a b ×ˢ uIoc c d) := by
  refine (hF.continuousOn.integrableOn_compact ((isCompact_uIcc (a := a) (b := b)).prod (isCompact_uIcc (a := c) (b := d)))).mono_set ?_
  exact Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc

private theorem int_inside {F : ℝ → ℝ → ℝ} (hF : Continuous F.uncurry)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    IntervalIntegrable (fun x => ∫ y in c..d, F x y) volume a b := by
  have h := rect_integrable hF a b c d
  rw [uIoc_of_le hab, uIoc_of_le hcd, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  simp only [intervalIntegral.integral_of_le hcd, intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact h.integral_prod_left


private theorem continuous_section {F : ℝ → ℝ → ℝ} (hF : Continuous F.uncurry)
    (z : ℝ) : Continuous (F z) := hF.comp (continuous_const.prodMk continuous_id)

private theorem rectangle_mono {F G : ℝ → ℝ → ℝ} (hF : Continuous F.uncurry)
    (hG : Continuous G.uncurry) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : ∀ z ∈ Icc a b, ∀ s ∈ Icc c d, F z s ≤ G z s) :
    (∫ z in a..b, ∫ s in c..d, F z s) ≤ ∫ z in a..b, ∫ s in c..d, G z s := by
  apply intervalIntegral.integral_mono_on hab (int_inside hF hab hcd) (int_inside hG hab hcd)
  intro z hz
  exact intervalIntegral.integral_mono_on hcd ((continuous_section hF z).intervalIntegrable _ _)
    ((continuous_section hG z).intervalIntegrable _ _) (h z hz)

private theorem rectangle_add {F G : ℝ → ℝ → ℝ} (hF : Continuous F.uncurry)
    (hG : Continuous G.uncurry) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ z in a..b, ∫ s in c..d, F z s+G z s) =
      (∫ z in a..b, ∫ s in c..d, F z s)+(∫ z in a..b, ∫ s in c..d, G z s) := by
  simp_rw [intervalIntegral.integral_add ((continuous_section hF _).intervalIntegrable _ _)
    ((continuous_section hG _).intervalIntegrable _ _)]
  exact intervalIntegral.integral_add (int_inside hF hab hcd) (int_inside hG hab hcd)


private def mixedCube (b n m : ℕ) (z s : ℝ) : ℝ :=
  cubicCoord b ((1-z)*s)^n*cubicCoord b (z*s)^m

private theorem mixedCube_cont (b n m : ℕ) : Continuous (mixedCube b n m).uncurry :=
  (((cubicCoord_continuous b).comp ((continuous_const.sub continuous_fst).mul continuous_snd)).pow n).mul
    (((cubicCoord_continuous b).comp (continuous_fst.mul continuous_snd)).pow m)

private theorem mixedCube_bound (b j : ℕ) (hjb : j ≤ b) {R : ℝ} (hR : (4:ℝ)^j ≤ R)
    (n m : ℕ) (hnm : (n=2 ∧ m=4) ∨ (n=4 ∧ m=2)) :
    (∫ z in (1/4:ℝ)..3/4, ∫ s in R..2*R, mixedCube b n m z s) ≤ 32*R*(3/16:ℝ)^j := by
  have hr : 0 < R := (show (0:ℝ)<4^j by positivity).trans_le hR
  have h := relative_fourier_change_variables (f := fun x => cubicCoord b x^n)
    (g := fun x => cubicCoord b x^m) ((cubicCoord_continuous b).pow _) ((cubicCoord_continuous b).pow _)
    (fun _ => pow_nonneg (cubicCoord_nonneg _ _) _) (fun _ => pow_nonneg (cubicCoord_nonneg _ _) _)
    hr (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1/4:ℝ) ≤ 3/4) (by norm_num)
  have h₁ := cubicCoord_band_moments hjb (hS := hR.trans (show R ≤ 4*R by linarith)) (-2*R)
  have h₂ := cubicCoord_band_moments hjb (hS := hR.trans (show R ≤ 2*R by linarith)) 0
  rw [show -2*R+4*R = 2*R by ring] at h₁
  rw [zero_add] at h₂
  refine h.trans ?_
  have hn (u : ℕ) : 0 ≤ ∫ t in (0:ℝ)..2*R, cubicCoord b t^u :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) (fun _ => pow_nonneg (cubicCoord_nonneg _ _) _)
  rcases hnm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁.1 (inv_nonneg.mpr hr.le))
      h₂.2 (hn _) (by positivity)).trans_eq ?_
    rw [show (3/16:ℝ)^j = (1/2:ℝ)^j*(3/8:ℝ)^j by rw [← mul_pow]; norm_num]
    field_simp
    ring
  · refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁.2 (inv_nonneg.mpr hr.le))
      h₂.1 (hn _) (by positivity)).trans_eq ?_
    rw [show (3/16:ℝ)^j = (1/2:ℝ)^j*(3/8:ℝ)^j by rw [← mul_pow]; norm_num]
    field_simp
    ring

theorem cubicProjection_two_band {j b : ℕ} (hjb : j ≤ b) {R : ℝ} (hR : (4:ℝ)^j ≤ R) :
    (∫ z in (1/4:ℝ)..3/4, ∫ s in R..2*R, cubicProjection b z s^3) ≤ 64*R*(3/16:ℝ)^j := by
  have hr := (show (0:ℝ)<4^j by positivity).trans_le hR
  have hr' : R ≤ 2*R := by linarith
  have hc : Continuous (Function.uncurry fun (z s : ℝ) => cubicProjection b z s^3) :=
    (cubicProjection_continuous b).pow 3
  have h := rectangle_mono (F := fun z s => cubicProjection b z s^3) hc
    (G := fun z s => mixedCube b 2 4 z s+mixedCube b 4 2 z s)
    ((mixedCube_cont _ _ _).add (mixedCube_cont _ _ _)) (by norm_num : (1/4:ℝ) ≤ 3/4) hr' (by
      intro z _ s _
      let A := cubicCoord b ((1-z)*s)
      let B := cubicCoord b (z*s)
      change (A*B)^3 ≤ A^2*B^4+A^4*B^2
      have hd : 0 ≤ (A*B*(A-B))^2 := sq_nonneg _
      have hp := pow_nonneg (mul_nonneg (cubicCoord_nonneg b ((1-z)*s)) (cubicCoord_nonneg b (z*s))) 3
      change 0 ≤ (A*B)^3 at hp
      linarith only [hd,hp])
  rw [rectangle_add (mixedCube_cont b 2 4) (mixedCube_cont b 4 2) (by norm_num) hr'] at h
  linarith only [h,mixedCube_bound b j hjb hR 2 4 (Or.inl ⟨rfl,rfl⟩),
    mixedCube_bound b j hjb hR 4 2 (Or.inr ⟨rfl,rfl⟩)]

theorem continuous_cubicWeight : Continuous cubicWeight := by
  unfold cubicWeight
  fun_prop (disch := positivity)

def cubicIntegrand (b : ℕ) (z s : ℝ) := cubicWeight s*cubicProjection b z s^3

theorem cubicIntegrand_continuous (b : ℕ) : Continuous (cubicIntegrand b).uncurry :=
  (continuous_cubicWeight.comp continuous_snd).mul ((cubicProjection_continuous b).pow 3)

theorem cubicIntegrand_nonneg (b : ℕ) (z s : ℝ) : 0 ≤ cubicIntegrand b z s :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _) (pow_nonneg (cubicProjection_nonneg _ _ _) _)

theorem cubicIntegrand_neg (b : ℕ) (z s : ℝ) : cubicIntegrand b z (-s) = cubicIntegrand b z s := by
  simp only [cubicIntegrand,cubicWeight,abs_neg,cubicProjection_neg]

theorem cubic_weighted_four_band (b q : ℕ) :
    (∫ z in (1/4:ℝ)..3/4, ∫ s in (4:ℝ)^q..(4:ℝ)^(q+1), cubicIntegrand b z s) ≤
    960*((4:ℝ)^q)^(1/16:ℝ)*4^q*(3/16:ℝ)^(min q b) := by
  let R := (4:ℝ)^q
  have hr : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hr₀ : 0 < R := by linarith
  have hρ : R ≤ (4:ℝ)^(q+1) := by rw [pow_succ]; change R ≤ R*4; linarith
  let W := 5*R^(1/16:ℝ)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hw (s : ℝ) (hs : s ∈ Icc R ((4:ℝ)^(q+1))) : cubicWeight s ≤ W := by
    unfold cubicWeight
    rw [abs_of_nonneg (hr₀.le.trans hs.1)]
    have hx : 1+s ≤ 5*R := by rw [pow_succ] at hs; change _ ∧ s ≤ R*4 at hs; linarith [hs.2]
    refine (Real.rpow_le_rpow (by linarith [hs.1]) hx (by norm_num)).trans ?_
    rw [Real.mul_rpow (by norm_num) hr₀.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
  have h := rectangle_mono (cubicIntegrand_continuous b) (G := fun z s => W*cubicProjection b z s^3)
    (continuous_const.mul ((cubicProjection_continuous b).pow 3))
    (by norm_num : (1/4:ℝ) ≤ 3/4) hρ (fun z _ s hs => mul_le_mul_of_nonneg_right
      (hw s hs) (pow_nonneg (cubicProjection_nonneg _ _ _) _))
  simp_rw [intervalIntegral.integral_const_mul] at h
  have hq : (4:ℝ)^min q b ≤ R := pow_le_pow_right₀ (by norm_num) (min_le_left q b)
  have hl := cubicProjection_two_band (min_le_right q b) hq
  have hh := cubicProjection_two_band (min_le_right q b) (hq.trans (show R ≤ 2*R by linarith))
  have hc : Continuous (Function.uncurry fun z s => cubicProjection b z s ^ 3) := (cubicProjection_continuous b).pow 3
  have hsplit (z : ℝ) : (∫ s in R..(4:ℝ)^(q+1), cubicProjection b z s^3) =
      (∫ s in R..2*R, cubicProjection b z s^3)+(∫ s in 2*R..2*(2*R), cubicProjection b z s^3) := by
    rw [intervalIntegral.integral_add_adjacent_intervals ((continuous_section hc z).intervalIntegrable _ _)
      ((continuous_section hc z).intervalIntegrable _ _)]
    rw [pow_succ,show 2*(2*R) = (4:ℝ)^q*4 by dsimp [R]; ring]
  simp_rw [hsplit] at h
  rw [intervalIntegral.integral_add (int_inside hc (by norm_num) (by linarith : R ≤ 2*R))
    (int_inside hc (by norm_num) (by linarith : 2*R ≤ 2*(2*R)))] at h
  refine (h.trans (mul_le_mul_of_nonneg_left (add_le_add hl hh) hW)).trans_eq ?_
  dsimp only [W,R]
  ring

end Favard
