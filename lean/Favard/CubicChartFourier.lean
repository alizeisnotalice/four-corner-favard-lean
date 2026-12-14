import Favard.CubicInfinite
import Favard.CubicCoefficientsMollifier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Fourier inversion of the chart kernel against a finite real measure. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped FourierTransform ComplexConjugate
namespace Favard

/-- Fourier transform of an arbitrary finite real law in the Favard normalization. -/
def lawFourier (μ : Measure ℝ) (s : ℝ) : ℂ := ∫ x, fourierAtom x s ∂μ

theorem continuous_chartFourierAtom : Continuous fourierAtom.uncurry := by
  unfold fourierAtom phaseRate Function.uncurry
  fun_prop

theorem continuous_chartFourierAtom_left (s : ℝ) : Continuous (fun x => fourierAtom x s) := by
  unfold fourierAtom phaseRate
  fun_prop

theorem fourier_eq_integral_atom (f : ℝ → ℂ) (s : ℝ) :
    𝓕 f s = ∫ x, fourierAtom x s * f x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1
  funext x
  unfold fourierAtom phaseRate
  rw [smul_eq_mul]
  congr 2
  push_cast
  ring

private theorem fourierAtom_freq_add (x a b : ℝ) :
    fourierAtom x (a+b) = fourierAtom x a * fourierAtom x b := by
  unfold fourierAtom
  rw [← Complex.exp_add]
  push_cast
  ring_nf

private theorem norm_fourierAtom_sub_le (x a b : ℝ) :
    ‖fourierAtom x a - fourierAtom x b‖ ≤ 2 * Real.pi * |x| * |a-b| := by
  have he : fourierAtom x a = fourierAtom x (a-b) * fourierAtom x b := by
    rw [← fourierAtom_freq_add, sub_add_cancel]
  rw [he, ← sub_one_mul, norm_mul, norm_fourierAtom, mul_one]
  have hphase : fourierAtom x (a-b) =
      Complex.exp (Complex.I*((-2*Real.pi*x*(a-b) : ℝ):ℂ)) := by
    unfold fourierAtom phaseRate
    congr 1
    push_cast
    ring
  rw [hphase]
  calc
    _ ≤ ‖(-2*Real.pi*x*(a-b) : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
      norm_num

private theorem atom_mul_integrable {f : ℝ → ℂ} (hf : Integrable f) (s : ℝ) :
    Integrable (fun x => fourierAtom x s * f x) := by
  refine hf.norm.mono' ((continuous_chartFourierAtom_left s).aestronglyMeasurable.mul
    hf.aestronglyMeasurable) ?_
  exact ae_of_all _ fun x => by simp [norm_fourierAtom]

/-- A finite first absolute moment gives the Lipschitz constant of the Fourier multiplier. -/
theorem norm_fourier_sub_le_firstMoment {f : ℝ → ℂ} (hf : Integrable f)
    (hm : Integrable (fun x => |x| * ‖f x‖)) (a b : ℝ) :
    ‖𝓕 f a-𝓕 f b‖ ≤ (2*Real.pi*(∫ x, |x| * ‖f x‖)) * |a-b| := by
  rw [fourier_eq_integral_atom, fourier_eq_integral_atom,
    ← integral_sub (atom_mul_integrable hf a) (atom_mul_integrable hf b)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h : Integrable (fun x => (2*Real.pi*|a-b|) * (|x| * ‖f x‖)) := hm.const_mul _
  have h' := ((atom_mul_integrable hf a).sub (atom_mul_integrable hf b)).norm
  refine (integral_mono h' h fun x => ?_).trans_eq ?_
  · rw [Pi.sub_apply, ← sub_mul, norm_mul]
    calc
      _ ≤ 2 * Real.pi * |x| * |a-b| * ‖f x‖ :=
        mul_le_mul_of_nonneg_right (norm_fourierAtom_sub_le x a b) (norm_nonneg _)
      _ = _ := by ring
  · rw [integral_const_mul]
    ring

/-- Unit-mass normalization for the dilation convention in the smoothing recurrence. -/
def chartScaledKernel (φ : ℝ → ℝ) (T x : ℝ) : ℝ := T*φ (T*x)

private theorem chartScaledKernel_inverse {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hi : Integrable (fun x => (φ x : ℂ))) (hF : Integrable (𝓕 (fun x => (φ x : ℂ))))
    {T : ℝ} (hT : 0 < T) (y : ℝ) :
    Complex.ofReal (chartScaledKernel φ T y) =
      ∫ s, fourierAtom y (-s) * 𝓕 (fun x => (φ x : ℂ)) (s/T) := by
  let f (x : ℝ) : ℂ := φ x
  have hC : Continuous f := Complex.continuous_ofReal.comp hφ
  have hI := congrFun (hC.fourierInv_fourier_eq hi hF) (T*y)
  rw [Real.fourierInv_eq_fourier_neg, fourier_eq_integral_atom] at hI
  let g (u : ℝ) := fourierAtom (T*y) (-u) * 𝓕 f u
  have hswap (u : ℝ) : fourierAtom u (-(T*y)) = fourierAtom (T*y) (-u) := by
    unfold fourierAtom phaseRate
    congr 1
    push_cast
    ring
  have hg : (∫ s, g s) = f (T*y) := by
    refine Eq.trans ?_ hI
    exact integral_congr_ae (ae_of_all _ fun s => by
      change fourierAtom (T*y) (-s)*𝓕 f s = fourierAtom s (-(T*y))*𝓕 f s
      rw [hswap s])
  rw [chartScaledKernel, Complex.ofReal_mul]
  change (T:ℂ)*f (T*y) = ∫ s, fourierAtom y (-s)*𝓕 f (s/T)
  have he (s : ℝ) : fourierAtom y (-s)*𝓕 f (s/T) = g (T⁻¹*s) := by
    unfold g
    rw [fourierAtom_mul_left y (-(T⁻¹*s)) T]
    have hh : T⁻¹*s = s/T := by rw [div_eq_mul_inv, mul_comm]
    rw [hh, show T * -(s/T) = -s by field_simp [hT.ne']]
  calc
    _ = (T : ℂ) * ∫ s, g s := congrArg (fun c : ℂ => (T:ℂ)*c) hg.symm
    _ = ∫ s, g (T⁻¹*s) := by
      rw [Measure.integral_comp_mul_left g T⁻¹, inv_inv, abs_of_pos hT, Complex.real_smul]
    _ = _ := integral_congr_ae (ae_of_all _ fun s => (he s).symm)

private theorem integral_atom_twice {μ : Measure ℝ} [IsFiniteMeasure μ] {g : ℝ → ℂ}
    (hc : Continuous g) (hi : Integrable g) (h : ℝ) :
    (∫ x, ∫ s, fourierAtom (h+x) (-s)*g s ∂volume ∂μ) =
      ∫ s, fourierAtom h (-s)*lawFourier μ (-s)*g s := by
  let f (x s : ℝ) := fourierAtom (h+x) (-s)*g s
  have hf : Continuous f.uncurry := by
    have hp : Continuous (fun p : ℝ × ℝ => (h+p.1,-p.2)) :=
      (continuous_const.add continuous_fst).prodMk continuous_snd.neg
    exact (continuous_chartFourierAtom.comp hp).mul (hc.comp continuous_snd)
  have hI : Integrable f.uncurry (μ.prod volume) := by
    refine (hi.norm.comp_snd μ).mono' hf.aestronglyMeasurable ?_
    exact ae_of_all _ fun p => by simp [f, Function.uncurry, norm_fourierAtom]
  change (∫ x, ∫ s, f x s ∂volume ∂μ) = _
  rw [integral_integral_swap hI]
  apply integral_congr_ae
  filter_upwards [] with s
  simp only [f, fourierAtom_add, integral_mul_const, integral_const_mul, lawFourier]

/-- Inversion and Fubini keep the signed contrast inside the conditional expectation. -/
theorem chartScaledKernel_contrast_integral_eq {μ : Measure ℝ} [IsFiniteMeasure μ]
    {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hi : Integrable (fun x => (φ x : ℂ))) (hF : Integrable (𝓕 (fun x => (φ x : ℂ))))
    {T : ℝ} (hT : 0 < T) (h : ℝ) :
    Complex.ofReal (∫ x, (chartScaledKernel φ (4*T) (h+x)-chartScaledKernel φ T (h+x)) ∂μ) =
      ∫ s, fourierAtom h (-s)*lawFourier μ (-s) *
        (𝓕 (fun x => (φ x : ℂ)) (s/(4*T))-𝓕 (fun x => (φ x : ℂ)) (s/T)) := by
  let F := 𝓕 (fun x => (φ x : ℂ))
  have hFc : Continuous F :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  let g (s : ℝ) := F (s/(4*T))-F (s/T)
  have hscale (R : ℝ) (hR : 0 < R) : Integrable (fun s => F (s/R)) := by
    simpa only [div_eq_mul_inv] using hF.comp_mul_right' (inv_ne_zero hR.ne')
  have hg : Integrable g := (hscale (4*T) (by positivity)).sub (hscale T hT)
  have hgc : Continuous g :=
    (hFc.comp (continuous_id.div_const _)).sub (hFc.comp (continuous_id.div_const _))
  rw [← integral_complex_ofReal]
  have he (x : ℝ) :
      Complex.ofReal (chartScaledKernel φ (4*T) (h+x)-chartScaledKernel φ T (h+x)) =
        ∫ s, fourierAtom (h+x) (-s)*g s := by
    have hI (R : ℝ) (hR : 0 < R) : Integrable (fun s => fourierAtom (h+x) (-s)*F (s/R)) := by
      have hAtom : Continuous (fun s : ℝ => fourierAtom (h+x) (-s)) := by
        unfold fourierAtom phaseRate
        fun_prop
      refine (hscale R hR).norm.mono'
        (hAtom.aestronglyMeasurable.mul (hscale R hR).aestronglyMeasurable) ?_
      exact ae_of_all _ fun s => by simp [norm_fourierAtom]
    rw [Complex.ofReal_sub, chartScaledKernel_inverse hφ hi hF (by positivity : 0 < 4*T),
      chartScaledKernel_inverse hφ hi hF hT, ← integral_sub (hI (4*T) (by positivity)) (hI T hT)]
    simp only [g, F, mul_sub]
  calc
    _ = ∫ x, ∫ s, fourierAtom (h+x) (-s)*g s ∂volume ∂μ :=
      integral_congr_ae (ae_of_all _ he)
    _ = _ := integral_atom_twice hgc hg h

theorem abs_chartScaledKernel_contrast_integral_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hi : Integrable (fun x => (φ x : ℂ))) (hF : Integrable (𝓕 (fun x => (φ x : ℂ))))
    {T : ℝ} (hT : 0 < T) (h : ℝ) :
    |∫ x, (chartScaledKernel φ (4*T) (h+x)-chartScaledKernel φ T (h+x)) ∂μ| ≤
      ∫ s, ‖𝓕 (fun x => (φ x : ℂ)) (s/(4*T))-𝓕 (fun x => (φ x : ℂ)) (s/T)‖ *
        ‖lawFourier μ (-s)‖ := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, chartScaledKernel_contrast_integral_eq hφ hi hF hT]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards [] with s
  rw [norm_mul, norm_mul, norm_fourierAtom, one_mul, mul_comm]

/-- The Fourier transform of a real law has even modulus. -/
theorem norm_lawFourier_neg (μ : Measure ℝ) (s : ℝ) :
    ‖lawFourier μ (-s)‖ = ‖lawFourier μ s‖ := by
  have hAtom (x : ℝ) : fourierAtom x (-s) = conj (fourierAtom x s) := by
    unfold fourierAtom phaseRate
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    ring
  simp only [lawFourier, hAtom, integral_conj, Complex.norm_conj]

/-- Exact metric scaling for the change from real chart coordinates to spatial coordinates. -/
theorem dist_cubicChart_affine (a : ℝ) {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    dist (a+d*x) (a+d*y) = d * dist x y := by
  simp only [Real.dist_eq]
  rw [show a+d*x-(a+d*y) = d*(x-y) by ring, abs_mul, abs_of_pos hd]

/-- The chart change and its inverse have Lipschitz constants `d` and `d⁻¹`. -/
theorem bilipschitz_cubicChart_affine (a : ℝ) {d : ℝ} (hd : 0 < d) :
    LipschitzWith ⟨d, hd.le⟩ (fun x : ℝ => a+d*x) ∧
      AntilipschitzWith ⟨d⁻¹, inv_nonneg.mpr hd.le⟩ (fun x : ℝ => a+d*x) := by
  constructor
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    exact (dist_cubicChart_affine a hd x y).le
  · refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    change dist x y ≤ d⁻¹ * dist (a+d*x) (a+d*y)
    rw [dist_cubicChart_affine a hd, ← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]

/-- The actual spatial mollifiers retain their signed contrast under a positive chart dilation. -/
theorem abs_cubicMollifier_affine_contrast_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hi : Integrable (fun x => (φ x : ℂ))) (hF : Integrable (𝓕 (fun x => (φ x : ℂ))))
    {d T : ℝ} (hd : 0 < d) (hT : 0 < T) (a : ℝ) :
    |∫ y, (cubicMollifier φ (4*T/d) (a+d*y) - cubicMollifier φ (T/d) (a+d*y)) ∂μ| ≤
      (1/d) * ∫ ξ, ‖𝓕 (fun x => (φ x : ℂ)) (ξ/(4*T)) - 𝓕 (fun x => (φ x : ℂ)) (ξ/T)‖ *
        ‖lawFourier μ ξ‖ := by
  have hscale (R y : ℝ) :
      cubicMollifier φ (R/d) (a+d*y) = (1/d) * chartScaledKernel φ R (a/d+y) := by
    unfold cubicMollifier chartScaledKernel
    rw [show R/d*(a+d*y) = R*(a/d+y) by field_simp [hd.ne']]
    ring
  simp_rw [hscale, ← mul_sub]
  rw [integral_const_mul, abs_mul, abs_of_pos (by positivity : 0 < 1/d)]
  have hb := abs_chartScaledKernel_contrast_integral_le (μ := μ) hφ hi hF hT (a/d)
  simp_rw [norm_lawFourier_neg] at hb
  exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- Pulling back the spatial contrast along a measurable real chart uses its actual image law. -/
theorem abs_cubicMollifier_map_contrast_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ)
    {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hi : Integrable (fun x => (φ x : ℂ))) (hF : Integrable (𝓕 (fun x => (φ x : ℂ))))
    {d T : ℝ} (hd : 0 < d) (hT : 0 < T) (a : ℝ) :
    |∫ ω, (cubicMollifier φ (4*T/d) (a+d*Y ω) - cubicMollifier φ (T/d) (a+d*Y ω)) ∂μ| ≤
      (1/d) * ∫ ξ, ‖𝓕 (fun x => (φ x : ℂ)) (ξ/(4*T)) - 𝓕 (fun x => (φ x : ℂ)) (ξ/T)‖ *
        ‖lawFourier (μ.map Y) ξ‖ := by
  have hc : Continuous (fun y : ℝ =>
      cubicMollifier φ (4*T/d) (a+d*y) - cubicMollifier φ (T/d) (a+d*y)) := by
    unfold cubicMollifier
    fun_prop
  have hb := abs_cubicMollifier_affine_contrast_le (μ := μ.map Y) hφ hi hF hd hT a
  rw [integral_map hY hc.aestronglyMeasurable] at hb
  exact hb

end Favard
