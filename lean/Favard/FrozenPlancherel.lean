import Favard.FrozenSpace
import Mathlib.Analysis.Fourier.LpSpace

/-! Plancherel and the two Cauchy–Schwarz steps for the frozen tail kernels. -/

noncomputable section
open MeasureTheory Set FourierTransform SchwartzMap
open scoped FourierTransform ComplexInnerProductSpace ContDiff
namespace Favard

/-- Agreement of the classical Fourier integral with the `L²` Fourier isometry on `L¹ ∩ L²`. -/
theorem classicalFourier_ae_eq_L2 {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    𝓕 f =ᵐ[volume] (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) := by
  let F := h₂.toLp f
  have hC : Continuous (𝓕 f) := by
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr h₁)]
    exact BoundedContinuousFunction.continuous _
  apply ae_eq_of_integral_contDiff_smul_eq hC.locallyIntegrable
    ((Lp.memLp (𝓕 F)).locallyIntegrable (by norm_num))
  intro g hg hgc
  have hgc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let G := hgc'.toSchwartzMap hg'
  have hswap : (∫ x, (𝓕 G x) * f x) = ∫ x, G x * 𝓕 f x := by
    simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip (ContinuousLinearMap.mul ℂ ℂ)
      (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner G.integrable h₁
  calc
    _ = ∫ x, G x * 𝓕 f x := by simp [G, Complex.real_smul]
    _ = ∫ x, (𝓕 G x) * f x := hswap.symm
    _ = ∫ x, (𝓕 G x) * F x := by
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx using by rw [show F x = f x from hx]
    _ = 𝓕 (Lp.toTemperedDistribution F) G := by
      simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply, smul_eq_mul]
    _ = Lp.toTemperedDistribution (𝓕 F) G := by rw [Lp.fourier_toTemperedDistribution_eq]
    _ = _ := by simp [G, Complex.real_smul]

/-- Unitary Plancherel for the pointwise real-line Fourier integral with phase `exp(-2π i x s)`. -/
theorem classicalFourier_energy {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    (∫ s, ‖𝓕 f s‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  let F := h₂.toLp f
  let G : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 F
  have he : (∫ s, ‖G s‖ ^ 2) = ∫ x, ‖F x‖ ^ 2 := by
    apply Complex.ofRealLI.injective
    have hh := Lp.inner_fourier_eq F F
    change (∫ x, inner ℂ (G x) (G x)) = ∫ x, inner ℂ (F x) (F x) at hh
    simpa [← LinearIsometry.integral_comp_comm, inner_self_eq_norm_sq_to_K] using hh
  calc
    _ = ∫ s, ‖G s‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [classicalFourier_ae_eq_L2 h₁ h₂] with x hx using by rw [show 𝓕 f x = G x from hx]
    _ = ∫ x, ‖F x‖ ^ 2 := he
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx using by rw [show F x = f x from hx]

/-- Cauchy–Schwarz over the supporting interval followed by classical Plancherel. -/
theorem integral_norm_le_sqrt_length_fourier {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hc : Continuous f) (hs : ∀ x ∉ Icc a b, f x = 0) :
    (∫ x, ‖f x‖) ≤ √(b-a) * √(∫ s, ‖𝓕 f s‖ ^ 2) := by
  let μ := volume.restrict (Icc a b)
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hcomp : HasCompactSupport f := HasCompactSupport.intro isCompact_Icc hs
  have h₂ : MemLp f 2 := hc.memLp_of_hasCompactSupport hcomp
  have h₁ : Integrable f := hc.integrable_of_hasCompactSupport hcomp
  have hconst : MemLp (fun _ : ℝ => (1:ℝ)) (ENNReal.ofReal 2) μ := memLp_const _
  have hnorm : MemLp (fun x => ‖f x‖) (ENNReal.ofReal 2) μ := by
    simpa [μ] using h₂.norm.restrict (s := Icc a b)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun _ => zero_le_one)
    (Filter.Eventually.of_forall fun x => norm_nonneg (f x)) hconst hnorm
  have hnorm₁ : (∫ x in Icc a b, ‖f x‖) = ∫ x, ‖f x‖ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hs x hx])
  have hnorm₂ : (∫ x in Icc a b, ‖f x‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hs x hx])
  rw [classicalFourier_energy h₁ h₂]
  simpa [μ, Real.sqrt_eq_rpow, Real.volume_real_Icc_of_le hab, hnorm₁, hnorm₂] using h

/-- The second Cauchy–Schwarz step for any finite probability distribution. -/
theorem weighted_integral_norm_le_sqrt_fourier {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (h₁ : ∑ i, w i = 1)
    (f : ι → ℝ → ℂ) {a b : ℝ} (hab : a ≤ b) (hc : ∀ i, Continuous (f i))
    (hs : ∀ i x, x ∉ Icc a b → f i x = 0) :
    (∑ i, w i * ∫ x, ‖f i x‖) ≤ √(b-a) * √(∑ i, w i * ∫ s, ‖𝓕 (f i) s‖^2) := by
  classical
  let E (i : ι) := ∫ s, ‖𝓕 (f i) s‖ ^ 2
  have hE (i : ι) : 0 ≤ E i := integral_nonneg (fun _ => sq_nonneg _)
  have hCS := Real.sum_sqrt_mul_sqrt_le Finset.univ hw (fun i => mul_nonneg (hw i) (hE i))
  have hmul (i : ι) : √(w i) * √(w i * E i) = w i * √(E i) := by
    rw [Real.sqrt_mul (hw i), ← mul_assoc, Real.mul_self_sqrt (hw i)]
  simp only [hmul, h₁, Real.sqrt_one, one_mul] at hCS
  calc
    _ ≤ ∑ i, w i * (√(b-a) * √(E i)) := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (integral_norm_le_sqrt_length_fourier hab (hc i) (hs i)) (hw i)
    _ = √(b-a) * ∑ i, w i * √(E i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left hCS (Real.sqrt_nonneg _)

/-- All the frozen centers are convex combinations of digits of absolute value at most one. -/
theorem frozenTail_off_Icc {l : ℕ} {z u : ℝ} (hz : z ∈ Icc (0:ℝ) 1)
    (hu : u ∉ Icc (-2:ℝ) 2) : frozenTail l z u = 0 := by
  have hT : 1 ≤ (4:ℝ)^l := one_le_pow₀ (by norm_num)
  have hd (v : DifferenceWord l) : |differencePrefix v| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := differencePrefix_bounds v
    exact abs_le.mpr ⟨by linarith [kernelScale_pos l], by linarith [kernelScale_pos l]⟩
  have hz' : 0 ≤ 1-z := sub_nonneg.mpr hz.2
  have hterm (v w : DifferenceWord l) :
      scaledTent ((4:ℝ)^l) (u + (1-z)*differencePrefix v + z*differencePrefix w) = 0 := by
    let c := (1-z)*differencePrefix v + z*differencePrefix w
    have hc : |c| ≤ 1 := calc
      _ ≤ |(1-z)*differencePrefix v| + |z*differencePrefix w| := abs_add_le _ _
      _ ≤ (1-z)*1 + z*1 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hz', abs_of_nonneg hz.1]
        exact add_le_add (mul_le_mul_of_nonneg_left (hd _) hz') (mul_le_mul_of_nonneg_left (hd _) hz.1)
      _ = 1 := by ring
    have hu' : 2 ≤ |u| := le_of_not_ge fun h => hu (abs_le.mp h)
    have hu'' : |u| ≤ |u+c| + |c| := by simpa using abs_sub (u+c) c
    have hl : 1 ≤ |u+c| := by linarith
    have harg : 1 ≤ |(4:ℝ)^l * (u+c)| := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (4:ℝ)^l)]
      exact one_le_mul_of_one_le_of_one_le hT hl
    rw [add_assoc]; change (4:ℝ)^l * max (1-|(4:ℝ)^l*(u+c)|) 0 = 0
    rw [max_eq_right (sub_nonpos.mpr harg), mul_zero]
  simp [frozenTail, hterm]

theorem continuous_frozenTail_space (l : ℕ) (z : ℝ) : Continuous (frozenTail l z) := by
  unfold frozenTail scaledTent tent
  fun_prop

/-- The complexified increment of the conditional frozen kernel. -/
def frozenTailDiff (l : ℕ) (z u : ℝ) : ℂ := ((frozenTail (l+1) z u - frozenTail l z u : ℝ) : ℂ)

theorem continuous_frozenTailDiff (l : ℕ) (z : ℝ) : Continuous (frozenTailDiff l z) :=
  Complex.continuous_ofReal.comp ((continuous_frozenTail_space _ _).sub (continuous_frozenTail_space _ _))

theorem frozenTailDiff_off_Icc {l : ℕ} {z u : ℝ} (hz : z ∈ Icc (0:ℝ) 1)
    (hu : u ∉ Icc (-2:ℝ) 2) : frozenTailDiff l z u = 0 := by
  simp [frozenTailDiff, frozenTail_off_Icc hz hu]

/-- The actual prefix ratios belong to the middle third of the unit interval. -/
theorem prefixRatio_mem_middleThird {m : ℕ} (v w : DifferenceWord m) :
    kernelA v/(kernelA v+kernelB w) ∈ Icc (1/3:ℝ) (2/3) := by
  have ha := kernelA_mem_Icc v
  have hb := kernelB_mem_Icc w
  have hk := kernelScale_pos m
  have hpos : 0 < kernelA v + kernelB w := by linarith [ha.1,hb.1]
  exact ⟨(le_div_iff₀ hpos).mpr (by linarith [ha.1,hb.2]),
    (div_le_iff₀ hpos).mpr (by linarith [ha.2,hb.1])⟩

private theorem prefixRatio_mem_unit {m : ℕ} (v w : DifferenceWord m) :
    kernelA v/(kernelA v+kernelB w) ∈ Icc (0:ℝ) 1 :=
  Icc_subset_Icc (by norm_num) (by norm_num) (prefixRatio_mem_middleThird v w)

/-- Finite Fourier energy is integrable for every admissible frozen difference. -/
theorem integrable_fourier_frozenTailDiff_sq (l : ℕ) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    Integrable (fun s => ‖𝓕 (frozenTailDiff l z) s‖ ^ 2) := by
  have hc := continuous_frozenTailDiff l z
  have hcomp : HasCompactSupport (frozenTailDiff l z) :=
    HasCompactSupport.intro isCompact_Icc (fun _ => frozenTailDiff_off_Icc hz)
  have h₂ : MemLp (frozenTailDiff l z) 2 := hc.memLp_of_hasCompactSupport hcomp
  have h₁ : Integrable (frozenTailDiff l z) := hc.integrable_of_hasCompactSupport hcomp
  have hF : MemLp (𝓕 (frozenTailDiff l z)) 2 :=
    (memLp_congr_ae (classicalFourier_ae_eq_L2 h₁ h₂)).mpr (Lp.memLp _)
  exact hF.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)

/-- Fourier transformation commutes with the successive-level difference on every frozen prefix. -/
theorem fourier_frozenTailDiff (l : ℕ) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (s : ℝ) :
    𝓕 (frozenTailDiff l z) s = 𝓕 (fun u => (frozenTail (l+1) z u : ℂ)) s -
      𝓕 (fun u => (frozenTail l z u : ℂ)) s := by
  have hint (n : ℕ) : Integrable (fun u => (frozenTail n z u : ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_frozenTail_space n z)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := (-2:ℝ)) (b := 2))
        (fun u hu => by simp [Function.comp_apply, frozenTail_off_Icc hz hu]))
  simp only [Real.fourier_eq, frozenTailDiff, Complex.ofReal_sub, smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff s).mpr (hint _))
    ((Real.fourierIntegral_convergent_iff s).mpr (hint _))

private theorem sum_prefix_weights (m : ℕ) (g : ℝ → ℝ → ℝ) :
    (∑ i : DifferenceWord m × DifferenceWord m, (kernelScale m)^2 * g (kernelA i.1) (kernelB i.2)) =
      kernelAverage m g := by
  rw [← Finset.mul_sum, Fintype.sum_prod_type]; rfl

/-- Integrability of the frequency function to which the dyadic band estimates apply. -/
theorem integrable_kernelAverage_fourier_frozenTailDiff_sq (m l : ℕ) :
    Integrable (fun s => kernelAverage m (fun a b => ‖𝓕 (frozenTailDiff l (a/(a+b))) s‖ ^ 2)) := by
  simp_rw [← sum_prefix_weights]
  exact integrable_finsetSum _ fun i _ =>
    (integrable_fourier_frozenTailDiff_sq l (prefixRatio_mem_unit i.1 i.2)).const_mul _

/-- The conditional spatial `L¹` increment is bounded by twice the square root of the
frequency integral of the actual prefix-averaged squared transform. -/
theorem kernelAverage_frozenTailDiff_L1_le (m l : ℕ) :
    kernelAverage m (fun a b => ∫ u, |frozenTail (l+1) (a/(a+b)) u - frozenTail l (a/(a+b)) u|) ≤
      2 * √(∫ s, kernelAverage m (fun a b => ‖𝓕 (frozenTailDiff l (a/(a+b))) s‖ ^ 2)) := by
  let z (i : DifferenceWord m × DifferenceWord m) := kernelA i.1 / (kernelA i.1 + kernelB i.2)
  have hp : (∑ _i : DifferenceWord m × DifferenceWord m, (kernelScale m)^2) = 1 := by
    simpa only [mul_one, kernelAverage_one] using sum_prefix_weights m (fun _ _ => (1:ℝ))
  have h := weighted_integral_norm_le_sqrt_fourier (fun _i => (kernelScale m)^2)
    (fun _i => sq_nonneg _) hp (fun i => frozenTailDiff l (z i)) (by norm_num : (-2:ℝ) ≤ 2)
    (fun _ => continuous_frozenTailDiff _ _) (fun i _ => frozenTailDiff_off_Icc (prefixRatio_mem_unit i.1 i.2))
  have henergy : (∫ s, kernelAverage m (fun a b => ‖𝓕 (frozenTailDiff l (a/(a+b))) s‖ ^ 2)) =
      ∑ i, (kernelScale m)^2 * ∫ s, ‖𝓕 (frozenTailDiff l (z i)) s‖ ^ 2 := by
    simp_rw [← sum_prefix_weights]; rw [integral_finsetSum]
    · simp only [integral_const_mul, z]
    · intro i _; exact (integrable_fourier_frozenTailDiff_sq l (prefixRatio_mem_unit i.1 i.2)).const_mul _
  rw [henergy, ← sum_prefix_weights]
  have hvol : √((2:ℝ)-(-2)) = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  simpa only [hvol, frozenTailDiff, Complex.norm_real, Real.norm_eq_abs, z] using h

end Favard
