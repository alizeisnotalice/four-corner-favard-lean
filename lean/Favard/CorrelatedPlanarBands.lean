import Favard.CorrelatedPlanarTruncate
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The band estimate for the correlated Fourier law and its two first
derivatives, and transport to the projection-frequency cone. -/
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
namespace Favard.CorrelatedPlanar

set_option maxHeartbeats 1200000

private theorem continuous_inner {G : ℝ → ℝ → ℝ} (hG : Continuous G.uncurry)
    (a b : ℝ) : Continuous (fun x => ∫ y in a..b, G x y) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG a b

private theorem integral_rectangle_add {G H : ℝ → ℝ → ℝ} (hG : Continuous G.uncurry)
    (hH : Continuous H.uncurry) (a b c d : ℝ) :
    (∫ x in a..b, ∫ y in c..d, G x y+H x y) =
      (∫ x in a..b, ∫ y in c..d, G x y) + (∫ x in a..b, ∫ y in c..d, H x y) := by
  have hg (x : ℝ) : IntervalIntegrable (G x) volume c d :=
    (hG.comp (continuous_const.prodMk continuous_id) : Continuous (G x)).intervalIntegrable _ _
  have hh (x : ℝ) : IntervalIntegrable (H x) volume c d :=
    (hH.comp (continuous_const.prodMk continuous_id) : Continuous (H x)).intervalIntegrable _ _
  simp_rw [intervalIntegral.integral_add (hg _) (hh _)]
  exact intervalIntegral.integral_add ((continuous_inner hG c d).intervalIntegrable _ _)
    ((continuous_inner hH c d).intervalIntegrable _ _)

private theorem integral_rectangle_mono {G H : ℝ → ℝ → ℝ} (hG : Continuous G.uncurry)
    (hH : Continuous H.uncurry) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hle : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, G x y ≤ H x y) :
    (∫ x in a..b, ∫ y in c..d, G x y) ≤ ∫ x in a..b, ∫ y in c..d, H x y := by
  apply intervalIntegral.integral_mono_on hab ((continuous_inner hG c d).intervalIntegrable _ _)
    ((continuous_inner hH c d).intervalIntegrable _ _)
  intro x hx
  exact intervalIntegral.integral_mono_on hcd
    ((hG.comp (continuous_const.prodMk continuous_id) : Continuous (G x)).intervalIntegrable _ _)
    ((hH.comp (continuous_const.prodMk continuous_id) : Continuous (H x)).intervalIntegrable _ _)
    (hle x hx)

private theorem periodic_rectangle_le {G : ℝ → ℝ → ℝ} (hG : Continuous G.uncurry)
    (h₀ : ∀ x y, 0 ≤ G x y) {T S : ℝ} (hT : 0 < T) (hS : T ≤ S)
    (hx : ∀ y, Function.Periodic (fun x => G x y) T) (hy : ∀ x, Function.Periodic (G x) T)
    (a b : ℝ) :
    (∫ x in a..a+S, ∫ y in b..b+S, G x y) ≤
      (2*S/T)^2 * (∫ x in (0:ℝ)..T, ∫ y in (0:ℝ)..T, G x y) := by
  let K := 2*S/T
  have hS₀ : 0 ≤ S := hT.le.trans hS
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hc₁ := continuous_inner hG b (b+S)
  have hc₂ := continuous_inner hG 0 T
  have hper : Function.Periodic (fun x => ∫ y in (0:ℝ)..T, G x y) T := by
    intro x
    simp_rw [hx _ x]
  calc
    _ ≤ ∫ x in a..a+S, K * (∫ y in (0:ℝ)..T, G x y) := by
      apply intervalIntegral.integral_mono_on (by linarith [hT,hS]) (hc₁.intervalIntegrable _ _)
        (continuous_const.mul hc₂ |>.intervalIntegrable _ _)
      intro x _
      exact periodic_integral_le hT hS (hy x)
        (hG.comp (continuous_const.prodMk continuous_id) : Continuous (G x)) (h₀ x) b
    _ = K*(∫ x in a..a+S, ∫ y in (0:ℝ)..T, G x y) := by rw [intervalIntegral.integral_const_mul]
    _ ≤ K*(K*(∫ x in (0:ℝ)..T, ∫ y in (0:ℝ)..T, G x y)) := by
      apply mul_le_mul_of_nonneg_left _ hK
      exact periodic_integral_le hT hS hper hc₂
        (fun x => intervalIntegral.integral_nonneg_of_forall hT.le (h₀ x)) a
    _ = _ := by dsimp [K]; ring

theorem Fourier_periodic_first (n : ℕ) (v : Word n → ℂ) (y : ℝ) :
    Function.Periodic (fun x => Fourier n v x y) ((4:ℝ)^n) := by
  rw [Fourier_eq_planarTrigSum]
  intro x
  simp only [planarTrigSum,periodChar_periodic (by positivity : (4:ℝ)^n ≠ 0) _ x]

theorem Fourier_periodic_second (n : ℕ) (v : Word n → ℂ) (x : ℝ) :
    Function.Periodic (Fourier n v x) ((4:ℝ)^n) := by
  rw [Fourier_eq_planarTrigSum]
  intro y
  simp only [planarTrigSum,periodChar_periodic (by positivity : (4:ℝ)^n ≠ 0) _ y]

theorem Fourier_rectangle_l2_le (n : ℕ) (v : Word n → ℂ) {S : ℝ} (hS : (4:ℝ)^n ≤ S) (a b : ℝ) :
    (∫ x in a..a+S, ∫ y in b..b+S, ‖Fourier n v x y‖^2) ≤ 4*S^2 * ∑ w, ‖v w‖^2 := by
  let T := (4:ℝ)^n
  have hT : 0 < T := by dsimp [T]; positivity
  have hc : Continuous (Function.uncurry (fun x y => ‖Fourier n v x y‖^2)) :=
    (continuous_Fourier_uncurry n v).norm.pow 2
  have h := periodic_rectangle_le hc (fun _ _ => sq_nonneg _) hT hS
    (fun y x => congrArg (fun z : ℂ => ‖z‖^2) (Fourier_periodic_first n v y x))
    (fun x y => congrArg (fun z : ℂ => ‖z‖^2) (Fourier_periodic_second n v x y)) a b
  change _ ≤ (2*S/T)^2*(∫ x in (0:ℝ)..(4:ℝ)^n, ∫ y in (0:ℝ)..(4:ℝ)^n, ‖Fourier n v x y‖^2) at h
  rw [Fourier_period_l2] at h
  refine h.trans_eq ?_
  change (2*S/T)^2*(T^2*∑ w, ‖v w‖^2) = _
  field_simp <;> ring

def jetEnergy (p : Law) (n : ℕ) (x y : ℝ) : ℝ :=
  ‖transform p n x y‖^2 + ‖gradient false p n x y‖^2 + ‖gradient true p n x y‖^2

theorem jetEnergy_nonneg (p : Law) (n : ℕ) (x y : ℝ) : 0 ≤ jetEnergy p n x y := by
  unfold jetEnergy
  positivity

theorem jetEnergy_continuous (p : Law) (n : ℕ) : Continuous (Function.uncurry (jetEnergy p n)) := by
  change Continuous (fun w : ℝ × ℝ => ‖transform p n w.1 w.2‖^2 +
    ‖gradient false p n w.1 w.2‖^2 + ‖gradient true p n w.1 w.2‖^2)
  unfold transform gradient
  exact (((continuous_Fourier_uncurry _ _).norm.pow 2).add
    ((continuous_Fourier_uncurry _ _).norm.pow 2)).add ((continuous_Fourier_uncurry _ _).norm.pow 2)

theorem jetEnergy_truncate {p : Law} (hp : Probability p) {j n : ℕ} (hjn : j ≤ n) (x y : ℝ) :
    jetEnergy p n x y ≤ (2+4*(2*Real.pi)^2)*jetEnergy p j x y := by
  let A := ‖transform p j x y‖
  let B := 2*Real.pi
  let X := ‖gradient false p j x y‖
  let Y := ‖gradient true p j x y‖
  have h₀ := pow_le_pow_left₀ (norm_nonneg _) (transform_truncate hp hjn x y) 2
  have hx := pow_le_pow_left₀ (norm_nonneg _) (gradient_truncate hp false hjn x y) 2
  have hy := pow_le_pow_left₀ (norm_nonneg _) (gradient_truncate hp true hjn x y) 2
  change ‖transform p n x y‖^2 ≤ A^2 at h₀
  change ‖gradient false p n x y‖^2 ≤ (X+B*A)^2 at hx
  change ‖gradient true p n x y‖^2 ≤ (Y+B*A)^2 at hy
  change ‖transform p n x y‖^2 + ‖gradient false p n x y‖^2 + ‖gradient true p n x y‖^2 ≤
    (2+4*B^2)*(A^2+X^2+Y^2)
  nlinarith only [h₀,hx,hy,sq_nonneg (X-B*A), sq_nonneg (Y-B*A), sq_nonneg A,
    mul_nonneg (sq_nonneg B) (sq_nonneg X),mul_nonneg (sq_nonneg B) (sq_nonneg Y)]

theorem gradient_weight_energy_le {p : Law} (hp : Probability p) (axis : Bool) (n : ℕ) :
    (∑ w : Word n, ‖(wordWeight p n w:ℂ)*phaseRate (center axis n w)‖^2) ≤
      (2*Real.pi)^2 * collision p n := by
  rw [← wordWeight_sq_sum p n,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (wordWeight_nonneg hp n w),norm_phaseRate,mul_pow]
  have hpw : |center axis n w|^2 ≤ 1 :=
    (pow_le_pow_left₀ (abs_nonneg _) (center_abs_le _ _ _) 2).trans_eq (one_pow 2)
  calc
    _ ≤ (wordWeight p n w)^2*((2*Real.pi)^2*1) := by gcongr
    _ = _ := by ring

private theorem jetEnergy_rectangle_initial {p : Law} (hp : Probability p) (n : ℕ)
    {S : ℝ} (hS : (4:ℝ)^n ≤ S) (a b : ℝ) :
    (∫ x in a..a+S, ∫ y in b..b+S, jetEnergy p n x y) ≤
      4*S^2*(1+2*(2*Real.pi)^2)*collision p n := by
  let f (x y : ℝ) := ‖transform p n x y‖^2
  let g (axis : Bool) (x y : ℝ) := ‖gradient axis p n x y‖^2
  have hf : Continuous f.uncurry := (continuous_Fourier_uncurry _ _).norm.pow 2
  have hg (axis : Bool) : Continuous (g axis).uncurry := (continuous_Fourier_uncurry _ _).norm.pow 2
  change (∫ x in a..a+S, ∫ y in b..b+S, (f x y+g false x y)+g true x y) ≤ _
  rw [integral_rectangle_add (G:=fun x y=> f x y+g false x y) (H:=g true) (hf.add (hg false)) (hg true),
    integral_rectangle_add hf (hg false)]
  have ht := Fourier_rectangle_l2_le n (fun w => (wordWeight p n w:ℂ)) hS a b
  simp_rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (wordWeight_nonneg hp n _),
    wordWeight_sq_sum] at ht
  have hy (axis : Bool) := (Fourier_rectangle_l2_le n
      (fun w => (wordWeight p n w:ℂ)*phaseRate (center axis n w)) hS a b).trans
    (mul_le_mul_of_nonneg_left (gradient_weight_energy_le hp axis n) (by positivity : 0 ≤ 4*S^2))
  exact (add_le_add (add_le_add ht (hy false)) (hy true)).trans_eq (by ring)

/-- The planar square-integral bound at any truncated period no longer than
the side of the square. The collision factor is a product over the positions. -/
theorem jetEnergy_rectangle {p : Law} (hp : Probability p) {j n : ℕ} (hjn : j ≤ n)
    {S : ℝ} (hS : (4:ℝ)^j ≤ S) (a b : ℝ) :
    (∫ x in a..a+S, ∫ y in b..b+S, jetEnergy p n x y) ≤
      (2+4*(2*Real.pi)^2)*(4*S^2*(1+2*(2*Real.pi)^2))*collision p j := by
  let K : ℝ := 2+4*(2*Real.pi)^2
  have hs : 0 ≤ S := (show (0:ℝ) ≤ 4^j by positivity).trans hS
  have h := integral_rectangle_mono (jetEnergy_continuous p n) (H:=fun x y => K*jetEnergy p j x y)
    (continuous_const.mul (jetEnergy_continuous p j)) (by linarith : a ≤ a+S) (by linarith : b ≤ b+S)
    (fun x _ y _ => jetEnergy_truncate hp hjn x y)
  simp_rw [intervalIntegral.integral_const_mul] at h
  exact (h.trans (mul_le_mul_of_nonneg_left (jetEnergy_rectangle_initial hp j hS a b)
    (by unfold K; positivity))).trans_eq (by unfold K; ring)

private theorem rect_integrable {G : ℝ → ℝ → ℝ} (hG : Continuous G.uncurry)
    (a b c d : ℝ) : IntegrableOn G.uncurry (uIoc a b ×ˢ uIoc c d) :=
  (hG.continuousOn.integrableOn_compact
    (isCompact_uIcc.prod isCompact_uIcc)).mono_set (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

/-- Cone transport for a continuous nonnegative planar integrand. Unlike
the product-band bound, this applies when the coordinates are correlated. -/
theorem cone_integral_le {G : ℝ → ℝ → ℝ} (hG : Continuous G.uncurry) (hG₀ : ∀ u v, 0 ≤ G u v)
    {a b R : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hR : 0 < R) :
    (∫ z in a..b, ∫ s in R..2*R, G (z*s) ((1-z)*s)) ≤
      R⁻¹ * (∫ u in (0:ℝ)..2*R, ∫ v in -2*R..2*R, G u v) := by
  have hR₂ : R ≤ 2*R := by linarith
  have h₀₂ : 0 ≤ 2*R := by linarith
  have hc₁ : Continuous (Function.uncurry (fun (z s : ℝ) => G (z*s) ((1-z)*s))) :=
    hG.comp ((continuous_fst.mul continuous_snd).prodMk
      ((continuous_const.sub continuous_fst).mul continuous_snd))
  have hc₁' : Continuous (Function.uncurry (fun (s z : ℝ) => G (z*s) ((1-z)*s))) :=
    hc₁.comp continuous_swap
  have hc₂ : Continuous (Function.uncurry (fun (s u : ℝ) => G u (s-u))) :=
    hG.comp (continuous_snd.prodMk (continuous_fst.sub continuous_snd))
  have hc₂' : Continuous (Function.uncurry (fun (u s : ℝ) => G u (s-u))) :=
    hc₂.comp continuous_swap
  have hside (s : ℝ) (hs : s ∈ Icc R (2*R)) :
      (∫ z in a..b, G (z*s) ((1-z)*s)) ≤ R⁻¹ * ∫ u in (0:ℝ)..2*R, G u (s-u) := by
    have hs' := hR.trans_le hs.1
    have he : (∫ z in a..b, G (z*s) ((1-z)*s)) = s⁻¹ * ∫ u in a*s..b*s, G u (s-u) := by
      have hh := intervalIntegral.integral_comp_mul_right (a := a) (b := b) (fun u => G u (s-u)) hs'.ne'
      simpa only [sub_mul,one_mul,smul_eq_mul] using hh
    rw [he]
    have hpos : 0 ≤ ∫ u in a*s..b*s, G u (s-u) := intervalIntegral.integral_nonneg_of_forall
      (mul_le_mul_of_nonneg_right hab hs'.le) (fun u => hG₀ _ _)
    apply mul_le_mul (inv_anti₀ hR hs.1) _ hpos (inv_nonneg.mpr hR.le)
    apply intervalIntegral.integral_mono_interval (mul_nonneg ha hs'.le)
      (mul_le_mul_of_nonneg_right hab hs'.le) ((mul_le_of_le_one_left hs'.le hb).trans hs.2)
      (Eventually.of_forall fun u => hG₀ _ _)
    exact (hc₂.comp (continuous_const.prodMk continuous_id) : Continuous (fun u => G u (s-u)))
      |>.intervalIntegrable _ _
  rw [intervalIntegral_intervalIntegral_swap (rect_integrable hc₁ a b R (2*R))]
  refine (intervalIntegral.integral_mono_on hR₂ ((continuous_inner hc₁' a b).intervalIntegrable _ _)
    ((continuous_inner hc₂ 0 (2*R)).intervalIntegrable _ _ |>.const_mul _) hside).trans ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral_intervalIntegral_swap (rect_integrable hc₂ R (2*R) 0 (2*R))]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hR.le)
  apply intervalIntegral.integral_mono_on h₀₂ ((continuous_inner hc₂' R (2*R)).intervalIntegrable _ _)
    ((continuous_inner hG (-2*R) (2*R)).intervalIntegrable _ _)
  intro u hu
  rw [intervalIntegral.integral_comp_sub_right (f:=G u)]
  exact intervalIntegral.integral_mono_interval (by linarith [hu.2]) (by linarith)
    (by linarith [hu.1]) (Eventually.of_forall (hG₀ u))
    ((hG.comp (continuous_const.prodMk continuous_id) : Continuous (G u)).intervalIntegrable _ _)

end Favard.CorrelatedPlanar
