import Favard.CubicSpectrum

/-! A common cubic Fourier integral controls independently rescaled factors. -/

noncomputable section
open Set MeasureTheory
namespace Favard

/-- The cubic integral uses the same frequency weight as the exterior estimate. -/
def weightedCube (f : ℝ → ℝ) (x : ℝ) : ℝ := cubicWeight x * (f x)^3

/-- The weighted product of three independently rescaled factors. -/
def weightedCubicTriple (f g h : ℝ → ℝ) (c d e x : ℝ) : ℝ :=
  cubicWeight x * f (c*x) * g (d*x) * h (e*x)

private theorem coefficient_weight_continuous : Continuous cubicWeight := by
  unfold cubicWeight
  fun_prop

private theorem coefficient_weight_nonneg (x : ℝ) : 0 ≤ cubicWeight x := by
  unfold cubicWeight
  positivity

private theorem coefficient_weight_scale_le {c : ℝ} (hc : 1/2 ≤ |c|) (x : ℝ) :
    cubicWeight x ≤ 2*cubicWeight (c*x) := by
  have h : 1+|x| ≤ 2*(1+|c*x|) := by
    rw [abs_mul]
    linarith only [mul_le_mul_of_nonneg_right hc (abs_nonneg x)]
  unfold cubicWeight
  refine (Real.rpow_le_rpow (by positivity) h (by norm_num)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))
    (by positivity)

private theorem coefficient_abs_inv_le {c : ℝ} (hc : 1/2 ≤ |c|) : |c|⁻¹ ≤ 2 := by
  rw [← one_div, div_le_iff₀ (by linarith : 0 < |c|)]
  linarith

private theorem coefficient_integral_comp_mul_Icc (f : ℝ → ℝ) {c R : ℝ}
    (hc : c ≠ 0) :
    (∫ x in Icc (-R) R, f (c*x)) = |c|⁻¹ * ∫ y in Icc (-(|c| * R)) (|c| * R), f y := by
  let S := Icc (-R) R
  let S' := Icc (-(|c| * R)) (|c| * R)
  have he : S.indicator (fun x => f (c*x)) = fun x => S'.indicator f (c*x) := by
    funext x
    have hm : c*x ∈ S' ↔ x ∈ S := by
      dsimp [S,S']
      rw [mem_Icc, mem_Icc, ← abs_le, ← abs_le, abs_mul, mul_le_mul_iff_right₀ (abs_pos.mpr hc)]
    simp only [indicator, hm]
  change (∫ x in S, f (c*x)) = |c|⁻¹ * ∫ y in S', f y
  rw [← integral_indicator measurableSet_Icc, he,
    Measure.integral_comp_mul_left (S'.indicator f) c, abs_inv, smul_eq_mul,
    integral_indicator measurableSet_Icc]

private theorem integral_weightedCube_rescale_cutoff {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hg₀ : ∀ x, 0 ≤ g x) (hgf : ∀ x, g x ≤ f x)
    {c R U : ℝ} (hc₀ : 1/2 ≤ |c|) (hc₁ : |c| ≤ 2) (hR : 0 ≤ R) (hRU : 2*R ≤ U) :
    (∫ x in Icc (-R) R, cubicWeight x * (g (c*x))^3) ≤
      4 * ∫ x in Icc (-U) U, weightedCube f x := by
  have hfc : Continuous (weightedCube f) := coefficient_weight_continuous.mul (hf.pow 3)
  have hge : Continuous (fun x => cubicWeight x * (g (c*x))^3) :=
    coefficient_weight_continuous.mul ((hg.comp (by fun_prop)).pow 3)
  have hfi : IntegrableOn (weightedCube f) (Icc (-U) U) := hfc.integrableOn_Icc
  have hfn (x : ℝ) : 0 ≤ weightedCube f x :=
    mul_nonneg (coefficient_weight_nonneg x) (pow_nonneg ((hg₀ x).trans (hgf x)) _)
  have hc : c ≠ 0 := abs_pos.mp (by linarith : 0 < |c|)
  have hsub : Icc (-(|c| * R)) (|c| * R) ⊆ Icc (-U) U := by
    have h := (mul_le_mul_of_nonneg_right hc₁ hR).trans hRU
    exact Icc_subset_Icc (by linarith) h
  have hm := setIntegral_mono_set hfi (ae_of_all _ hfn) hsub.eventuallySubset
  have hbig : 0 ≤ ∫ x in Icc (-U) U, weightedCube f x := integral_nonneg hfn
  calc
    _ ≤ ∫ x in Icc (-R) R, 2*weightedCube f (c*x) := by
      apply setIntegral_mono_on hge.integrableOn_Icc
        ((hfc.comp (by fun_prop : Continuous fun x : ℝ => c*x)).const_mul 2).integrableOn_Icc
        measurableSet_Icc
      intro x _
      simp only [weightedCube, Function.comp_apply]
      rw [← mul_assoc]
      exact mul_le_mul (coefficient_weight_scale_le hc₀ x)
        (pow_le_pow_left₀ (hg₀ _) (hgf _) 3) (pow_nonneg (hg₀ _) _) (by positivity [coefficient_weight_nonneg (c*x)])
    _ = 2 * (|c|⁻¹ * ∫ x in Icc (-(|c| * R)) (|c| * R), weightedCube f x) := by
      rw [integral_const_mul, coefficient_integral_comp_mul_Icc (weightedCube f) hc]
    _ ≤ 2 * (|c|⁻¹ * ∫ x in Icc (-U) U, weightedCube f x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr (abs_nonneg c))) (by norm_num)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (coefficient_abs_inv_le hc₀) hbig
      linarith only [h]

private theorem integral_weightedCube_rescale_full {f g : ℝ → ℝ} (hg : Continuous g)
    (hfint : Integrable (weightedCube f)) (hg₀ : ∀ x, 0 ≤ g x) (hgf : ∀ x, g x ≤ f x)
    {c : ℝ} (hc₀ : 1/2 ≤ |c|) :
    Integrable (fun x => cubicWeight x * (g (c*x))^3) ∧
      (∫ x, cubicWeight x * (g (c*x))^3) ≤ 4 * ∫ x, weightedCube f x := by
  have hc : c ≠ 0 := abs_pos.mp (by linarith : 0 < |c|)
  have hdom := (hfint.comp_mul_left' hc).const_mul 2
  have hpoint (x : ℝ) : cubicWeight x*(g (c*x))^3 ≤ 2*weightedCube f (c*x) := by
    unfold weightedCube
    rw [← mul_assoc]
    exact mul_le_mul (coefficient_weight_scale_le hc₀ x)
      (pow_le_pow_left₀ (hg₀ _) (hgf _) 3) (pow_nonneg (hg₀ _) _) (by positivity [coefficient_weight_nonneg (c*x)])
  have hcont : Continuous (fun x => cubicWeight x * (g (c*x))^3) :=
    coefficient_weight_continuous.mul ((hg.comp (by fun_prop)).pow 3)
  have hint : Integrable (fun x => cubicWeight x * (g (c*x))^3) := by
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (coefficient_weight_nonneg _) (pow_nonneg (hg₀ _) _))]
    exact hpoint x
  refine ⟨hint, ?_⟩
  have hfn (x : ℝ) : 0 ≤ weightedCube f x :=
    mul_nonneg (coefficient_weight_nonneg x) (pow_nonneg ((hg₀ x).trans (hgf x)) _)
  calc
    _ ≤ ∫ x, 2*weightedCube f (c*x) := integral_mono hint hdom hpoint
    _ = 2*(|c|⁻¹ * ∫ x, weightedCube f x) := by
      rw [integral_const_mul, Measure.integral_comp_mul_left (weightedCube f), abs_inv, smul_eq_mul]
    _ ≤ _ := by
      have hbig : 0 ≤ ∫ x, weightedCube f x := integral_nonneg hfn
      have h := mul_le_mul_of_nonneg_right (coefficient_abs_inv_le hc₀) hbig
      linarith only [h]

private theorem triple_le_mean_cubes {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a*b*c ≤ (a^3+b^3+c^3)/3 := by
  have he : (a+b+c)*((a-b)^2+(b-c)^2+(c-a)^2) = 2*(a^3+b^3+c^3-3*a*b*c) := by ring
  have h := mul_nonneg (add_nonneg (add_nonneg ha hb) hc)
    (add_nonneg (add_nonneg (sq_nonneg (a-b)) (sq_nonneg (b-c))) (sq_nonneg (c-a)))
  rw [he] at h
  linarith only [h]

private theorem integrate_weighted_cubicTriple {μ : Measure ℝ} {f g h : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) (hh₀ : ∀ x, 0 ≤ h x)
    (hfi : Integrable (weightedCube f) μ) (hgi : Integrable (weightedCube g) μ)
    (hhi : Integrable (weightedCube h) μ) {B : ℝ}
    (hfb : (∫ x, weightedCube f x ∂μ) ≤ B) (hgb : (∫ x, weightedCube g x ∂μ) ≤ B)
    (hhb : (∫ x, weightedCube h x ∂μ) ≤ B) :
    Integrable (fun x => cubicWeight x*f x*g x*h x) μ ∧
      (∫ x, cubicWeight x*f x*g x*h x ∂μ) ≤ B := by
  have hdom : Integrable (fun x => (weightedCube f x + weightedCube g x + weightedCube h x)/3) μ :=
    ((hfi.add hgi).add hhi).div_const 3
  have hpoint (x : ℝ) : cubicWeight x*f x*g x*h x ≤ (weightedCube f x + weightedCube g x + weightedCube h x)/3 := by
    unfold weightedCube
    have h := mul_le_mul_of_nonneg_left (triple_le_mean_cubes (hf₀ x) (hg₀ x) (hh₀ x))
      (coefficient_weight_nonneg x)
    linarith only [h]
  have hcont : Continuous (fun x => cubicWeight x*f x*g x*h x) :=
    ((coefficient_weight_continuous.mul hf).mul hg).mul hh
  have hint : Integrable (fun x => cubicWeight x*f x*g x*h x) μ := by
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [coefficient_weight_nonneg x, hf₀ x, hg₀ x, hh₀ x])]
    exact hpoint x
  refine ⟨hint, ?_⟩
  calc
    _ ≤ ∫ x, (weightedCube f x + weightedCube g x + weightedCube h x)/3 ∂μ := integral_mono hint hdom hpoint
    _ = ((∫ x, weightedCube f x ∂μ)+(∫ x, weightedCube g x ∂μ)+(∫ x, weightedCube h x ∂μ))/3 := by
      rw [integral_div]
      change (∫ x, ((weightedCube f + weightedCube g)+weightedCube h) x ∂μ)/3 = _
      rw [integral_add' (hfi.add hgi) hhi, integral_add' hfi hgi]
    _ ≤ _ := by linarith only [hfb,hgb,hhb]

/-- The coefficient estimate on a finite frequency window. The dominating cube
needs to be integrated only out to twice the input window. -/
theorem weightedCubicTriple_cutoff {f f₁ f₂ f₃ : ℝ → ℝ}
    (hf : Continuous f) (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hf₃ : Continuous f₃)
    (h₁ : ∀ x, 0 ≤ f₁ x ∧ f₁ x ≤ f x) (h₂ : ∀ x, 0 ≤ f₂ x ∧ f₂ x ≤ f x)
    (h₃ : ∀ x, 0 ≤ f₃ x ∧ f₃ x ≤ f x) {c₁ c₂ c₃ R U : ℝ}
    (hc₁ : |c₁| ∈ Icc (1/2:ℝ) 2) (hc₂ : |c₂| ∈ Icc (1/2:ℝ) 2) (hc₃ : |c₃| ∈ Icc (1/2:ℝ) 2)
    (hR : 0 ≤ R) (hRU : 2*R ≤ U) :
    (∫ x in Icc (-R) R, weightedCubicTriple f₁ f₂ f₃ c₁ c₂ c₃ x) ≤
      4 * ∫ x in Icc (-U) U, weightedCube f x := by
  let g₁ (x : ℝ) := f₁ (c₁*x)
  let g₂ (x : ℝ) := f₂ (c₂*x)
  let g₃ (x : ℝ) := f₃ (c₃*x)
  have g₁c : Continuous g₁ := hf₁.comp (by fun_prop)
  have g₂c : Continuous g₂ := hf₂.comp (by fun_prop)
  have g₃c : Continuous g₃ := hf₃.comp (by fun_prop)
  have gi (g : ℝ → ℝ) (hg : Continuous g) : IntegrableOn (weightedCube g) (Icc (-R) R) :=
    (coefficient_weight_continuous.mul (hg.pow 3)).integrableOn_Icc
  exact (integrate_weighted_cubicTriple g₁c g₂c g₃c (fun x => (h₁ _).1) (fun x => (h₂ _).1)
    (fun x => (h₃ _).1) (gi g₁ g₁c) (gi g₂ g₂c) (gi g₃ g₃c)
    (integral_weightedCube_rescale_cutoff hf hf₁ (fun x => (h₁ x).1) (fun x => (h₁ x).2) hc₁.1 hc₁.2 hR hRU)
    (integral_weightedCube_rescale_cutoff hf hf₂ (fun x => (h₂ x).1) (fun x => (h₂ x).2) hc₂.1 hc₂.2 hR hRU)
    (integral_weightedCube_rescale_cutoff hf hf₃ (fun x => (h₃ x).1) (fun x => (h₃ x).2) hc₃.1 hc₃.2 hR hRU)).2

/-- The corresponding full-line estimate also establishes integrability. -/
theorem weightedCubicTriple_full {f f₁ f₂ f₃ : ℝ → ℝ}
    (hf : Integrable (weightedCube f)) (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hf₃ : Continuous f₃)
    (h₁ : ∀ x, 0 ≤ f₁ x ∧ f₁ x ≤ f x) (h₂ : ∀ x, 0 ≤ f₂ x ∧ f₂ x ≤ f x)
    (h₃ : ∀ x, 0 ≤ f₃ x ∧ f₃ x ≤ f x) {c₁ c₂ c₃ : ℝ}
    (hc₁ : 1/2 ≤ |c₁|) (hc₂ : 1/2 ≤ |c₂|) (hc₃ : 1/2 ≤ |c₃|) :
    Integrable (weightedCubicTriple f₁ f₂ f₃ c₁ c₂ c₃) ∧
      (∫ x, weightedCubicTriple f₁ f₂ f₃ c₁ c₂ c₃ x) ≤ 4 * ∫ x, weightedCube f x := by
  have hg₁ := integral_weightedCube_rescale_full hf₁ hf (fun x => (h₁ x).1) (fun x => (h₁ x).2) hc₁
  have hg₂ := integral_weightedCube_rescale_full hf₂ hf (fun x => (h₂ x).1) (fun x => (h₂ x).2) hc₂
  have hg₃ := integral_weightedCube_rescale_full hf₃ hf (fun x => (h₃ x).1) (fun x => (h₃ x).2) hc₃
  exact integrate_weighted_cubicTriple (hf₁.comp (by fun_prop)) (hf₂.comp (by fun_prop))
    (hf₃.comp (by fun_prop)) (fun x => (h₁ _).1) (fun x => (h₂ _).1) (fun x => (h₃ _).1)
    hg₁.1 hg₂.1 hg₃.1 hg₁.2 hg₂.2 hg₃.2

theorem cubicProjection_truncate {b j : ℕ} (h : b ≤ j) (z s : ℝ) : cubicProjection j z s ≤ cubicProjection b z s :=
  mul_le_mul (cubicCoord_truncate h _) (cubicCoord_truncate h _) (cubicCoord_nonneg _ _) (cubicCoord_nonneg _ _)

/-- The finite coefficient bound for the projected Cantor Fourier moduli. -/
theorem cubicProjection_triple_coeff_le (b j₁ j₂ j₃ : ℕ) (h₁ : b ≤ j₁) (h₂ : b ≤ j₂) (h₃ : b ≤ j₃)
    (z : ℝ) {c₁ c₂ c₃ R : ℝ} (hc₁ : |c₁| ∈ Icc (1/2:ℝ) 2) (hc₂ : |c₂| ∈ Icc (1/2:ℝ) 2)
    (hc₃ : |c₃| ∈ Icc (1/2:ℝ) 2) (hR : 0 ≤ R) (hRU : 2*R ≤ cubicCutoff b) :
    (∫ x in -R..R, weightedCubicTriple (cubicProjection j₁ z) (cubicProjection j₂ z) (cubicProjection j₃ z)
      c₁ c₂ c₃ x) ≤ 4 * ∫ x in -(cubicCutoff b)..cubicCutoff b, weightedCube (cubicProjection b z) x := by
  have hcont (k : ℕ) : Continuous (cubicProjection k z) :=
    (cubicProjection_continuous k).comp (continuous_const.prodMk continuous_id)
  have h := weightedCubicTriple_cutoff (hcont b) (hcont j₁) (hcont j₂) (hcont j₃)
    (fun x => ⟨cubicProjection_nonneg j₁ z x, cubicProjection_truncate h₁ z x⟩)
    (fun x => ⟨cubicProjection_nonneg j₂ z x, cubicProjection_truncate h₂ z x⟩)
    (fun x => ⟨cubicProjection_nonneg j₃ z x, cubicProjection_truncate h₃ z x⟩)
    hc₁ hc₂ hc₃ hR hRU
  have hU : 0 ≤ cubicCutoff b := (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hR).trans hRU
  rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    intervalIntegral.integral_of_le (by linarith : -(cubicCutoff b) ≤ cubicCutoff b),
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  exact h

end Favard
