import Favard.LaggedFourierPlanarLink
import Favard.CorrelatedPlanarProjected
import Favard.LaggedSquareRegularity
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The actual tilted spatial increment and its fixed-space angular derivative
have the correlated projected symbols used in the frequency estimate. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal FourierTransform Topology
namespace Favard

set_option maxHeartbeats 250000
set_option linter.unusedSimpArgs false

private theorem laggedTent_differentiableAt {x : ℝ} (h₀ : x ≠ 0)
    (h₁ : x ≠ 1) (hm : x ≠ -1) : DifferentiableAt ℝ tent x := by
  have hA := (differentiableAt_id : DifferentiableAt ℝ (id : ℝ → ℝ) x).abs h₀
  have hc : |x| ≠ 1 := by
    intro hh
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx] at hh; exact h₁ hh
    · rw [abs_of_neg (lt_of_not_ge hx)] at hh
      exact hm (by linarith only [hh])
  by_cases ht : |x| < 1
  · have he : tent =ᶠ[𝓝 x] fun u => 1-|u| :=
      (continuous_abs.continuousAt.eventually_lt continuousAt_const ht).mono fun u hu =>
        max_eq_left (sub_nonneg.mpr hu.le)
    exact ((differentiableAt_const _).sub hA).congr_of_eventuallyEq he
  · have ht' : 1 < |x| := lt_of_le_of_ne (le_of_not_gt ht) (Ne.symm hc)
    have he : tent =ᶠ[𝓝 x] fun _ => (0:ℝ) :=
      (continuousAt_const.eventually_lt continuous_abs.continuousAt ht').mono fun u hu =>
        max_eq_right (sub_nonpos.mpr hu.le)
    exact (differentiableAt_const _).congr_of_eventuallyEq he

private theorem ae_laggedMixedTent_differentiable (P : List ℝ)
    (A B C z : ℝ) (hA : A ≠ 0) :
    ∀ᵐ x : ℝ, DifferentiableAt ℝ (fun w => laggedMixedTransfer (3*w) P tent (A*x+B*w+C)) z := by
  classical
  induction P generalizing A B C with
  | nil =>
    have hne (v : ℝ) : ∀ᵐ x : ℝ, A*x+B*z+C ≠ v := by
      filter_upwards [volume.ae_ne ((v-B*z-C)/A)] with x hx
      intro he
      apply hx
      apply (eq_div_iff hA).mpr
      linarith only [he]
    filter_upwards [hne 0,hne 1,hne (-1)] with x h₀ h₁ hm
    exact (laggedTent_differentiableAt h₀ h₁ hm).comp z (by fun_prop)
  | cons h P ih =>
    have h (i j : Fin 3) : ∀ᵐ x : ℝ, DifferentiableAt ℝ (fun w =>
        laggedMixedTransfer (3*w) P tent (4*(A*x+B*w+C)+transferStep i*(3*w)+
          transferStep j*(3-3*w))) z := by
      have he (x w : ℝ) : 4*(A*x+B*w+C)+transferStep i*(3*w)+transferStep j*(3-3*w) =
          (4*A)*x+(4*B+3*(transferStep i-transferStep j))*w+(4*C+3*transferStep j) := by ring
      simp_rw [he]
      exact ih (4*A) (4*B+3*(transferStep i-transferStep j)) (4*C+3*transferStep j)
        (mul_ne_zero (by norm_num) hA)
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)] with x hx
    unfold laggedMixedTransfer laggedTiltedTransfer
    exact (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
      (hx i j).const_mul _).const_mul _

private theorem ae_laggedSuffix_differentiable (h : ℝ) (b : ℕ) (z : ℝ) :
    ∀ᵐ u : ℝ, DifferentiableAt ℝ (fun w => laggedSuffixIncrement h b w u) z := by
  filter_upwards
    [ae_laggedMixedTent_differentiable (List.replicate (b+1) h) 1 0 0 z one_ne_zero,
     ae_laggedMixedTent_differentiable (List.replicate b h) 1 0 0 z one_ne_zero] with u h₁ h₂
  have h₁' : DifferentiableAt ℝ (fun w => laggedMixedTransfer (3*w)
      (List.replicate (b+1) h) tent u) z := by simpa only [one_mul,zero_mul,add_zero] using h₁
  have h₂' : DifferentiableAt ℝ (fun w => laggedMixedTransfer (3*w)
      (List.replicate b h) tent u) z := by simpa only [one_mul,zero_mul,add_zero] using h₂
  exact h₁'.sub h₂'

private theorem laggedSuffix_integrable (h : ℝ) (b : ℕ) (z : ℝ) :
    Integrable (fun u => (laggedSuffixIncrement h b z u : ℂ)) := by
  have h := (integrable_laggedMixedTent (List.replicate (b+1) h) (3*z)).sub
      (integrable_laggedMixedTent (List.replicate b h) (3*z))
  refine h.congr (ae_of_all _ fun u => ?_)
  simp only [laggedSuffixIncrement,Complex.ofReal_sub,Pi.sub_apply]

private theorem fourier_laggedSuffix (h : ℝ) (b : ℕ) (z s : ℝ) :
    𝓕 (fun x => (laggedSuffixIncrement h b z x : ℂ)) s =
      CorrelatedPlanar.projectedDiff (laggedConstantLaw h) b z (-s) := by
  have he : (fun x => (laggedSuffixIncrement h b z x : ℂ)) =
      (fun x => (laggedMixedTransfer (3*z) (List.replicate (b+1) h) tent x : ℂ)) -
      (fun x => (laggedMixedTransfer (3*z) (List.replicate b h) tent x : ℂ)) := by
    funext x
    simp [laggedSuffixIncrement]
  have hmul (P : List ℝ) : Integrable (fun x => fourierAtom x s *
      (laggedMixedTransfer (3*z) P tent x : ℂ)) := by
    have hc : Continuous (fourierAtom · s) := by unfold fourierAtom phaseRate; fun_prop
    have hI := integrable_laggedMixedTent P (3*z)
    apply hI.norm.mono' (hc.aestronglyMeasurable.mul hI.aestronglyMeasurable)
    exact ae_of_all _ fun x => by simp [norm_mul,norm_fourierAtom]
  have he' : 𝓕 (fun x => (laggedSuffixIncrement h b z x : ℂ)) s =
      𝓕 (fun x => (laggedMixedTransfer (3*z) (List.replicate (b+1) h) tent x : ℂ)) s -
       𝓕 (fun x => (laggedMixedTransfer (3*z) (List.replicate b h) tent x : ℂ)) s := by
    simp only [laggedComplexFourier_integral,he,Pi.sub_apply,mul_sub]
    exact integral_sub (hmul _) (hmul _)
  rw [he']
  simp only [Pi.sub_apply,fourier_lagged_projected,laggedProjectedSymbol_eq_correlation,
    CorrelatedPlanar.projectedDiff,CorrelatedPlanar.projection,CorrelatedPlanar.tentSymbol,
    neg_div,mul_neg,Real.sinc_neg]

private theorem fourier_laggedSuffix_deriv (h : ℝ) (b : ℕ) {z : ℝ} (hz : z ∈ Ioo 0 1) (s : ℝ) :
    𝓕 (fun u => ((deriv (fun w => laggedSuffixIncrement h b w u) z : ℝ) : ℂ)) s =
      CorrelatedPlanar.projectedGrad (laggedConstantLaw h) b z (-s) := by
  let F (w u : ℝ) : ℂ := fourierAtom u s * (laggedSuffixIncrement h b w u : ℂ)
  let G (u : ℝ) : ℂ := fourierAtom u s * ((deriv (fun w => laggedSuffixIncrement h b w u) z : ℝ) : ℂ)
  have hA : Continuous (fourierAtom · s) := by unfold fourierAtom phaseRate; fun_prop
  have hF (w : ℝ) : Continuous (F w) := by
    have hW : Continuous (fun u : ℝ => (w,u)) := continuous_const.prodMk continuous_id
    have hc := (laggedSuffix_joint_continuous h b).comp hW
    exact hA.mul (Complex.continuous_ofReal.comp hc)
  let f (u w : ℝ) : ℝ := laggedSuffixIncrement h b w u
  have hs : Continuous (fun p : ℝ × ℝ => (p.2,p.1)) :=
    continuous_snd.prodMk continuous_fst
  have hsw := (laggedSuffix_joint_continuous h b).comp hs
  have hc : Continuous (fun p : ℝ × ℝ => f p.1 p.2) := by
    simpa only [Function.comp_def,f] using hsw
  have hM : Measurable (fun p : ℝ × ℝ => deriv (f p.1) p.2) :=
    measurable_deriv_with_param (show Continuous f.uncurry from hc)
  have hD : Measurable (fun u => deriv (fun w => laggedSuffixIncrement h b w u) z) := by
    have hmap : Measurable (fun u : ℝ => (u,z)) := measurable_id.prodMk measurable_const
    have h' := hM.comp hmap
    simpa only [Function.comp_def,f] using h'
  have hG : AEStronglyMeasurable G :=
    (hA.measurable.mul (Complex.continuous_ofReal.measurable.comp hD)).aestronglyMeasurable
  have hiF : Integrable (F z) := by
    have hA' : Integrable (fun u => ‖(laggedSuffixIncrement h b z u : ℂ)‖) :=
      (laggedSuffix_integrable h b z).norm
    have hpoint (u : ℝ) : ‖F z u‖ ≤ ‖(laggedSuffixIncrement h b z u : ℂ)‖ := by
      simp [F,norm_mul,norm_fourierAtom]
    exact hA'.mono' (hF z).aestronglyMeasurable (ae_of_all _ hpoint)
  obtain ⟨K,hK⟩ := laggedSuffix_param_lip h b
  let B : ℝ → ℝ := (Icc (-1:ℝ) 1).indicator (fun _ => (K:ℝ))
  have hBi : Integrable B := integrable_indicator_iff measurableSet_Icc |>.mpr
    (integrableOn_const measure_Icc_lt_top.ne)
  have hLip (u : ℝ) : LipschitzOnWith (Real.nnabs (B u)) (F · u) (Ioo 0 1) := by
    by_cases hu : u ∈ Icc (-1:ℝ) 1
    · have he : Real.nnabs (B u) = K := by
        ext
        simp [B,hu,abs_of_nonneg K.coe_nonneg]
      rw [he]
      apply LipschitzOnWith.of_dist_le_mul
      intro w hw v hv
      simpa [F,dist_eq_norm, ← mul_sub,norm_mul,norm_fourierAtom,← Complex.ofReal_sub] using
        (hK u).dist_le_mul w v
    · have hu' : 1 < |u| := lt_of_not_ge fun h => hu (abs_le.1 h)
      apply LipschitzOnWith.of_dist_le_mul
      intro w hw v hv
      simp [F,B,hu,laggedSuffixIncrement_off (Ioo_subset_Icc_self hw) hu' h b,
        laggedSuffixIncrement_off (Ioo_subset_Icc_self hv) hu' h b]
  have hderiv : ∀ᵐ u : ℝ, HasDerivAt (F · u) (G u) z := by
    filter_upwards [ae_laggedSuffix_differentiable h b z] with u hu
    exact hu.hasDerivAt.ofReal_comp.const_mul _
  have H := (hasDerivAt_integral_of_dominated_loc_of_lip (F := F) (F' := G) (bound := B)
    (isOpen_Ioo.mem_nhds hz) (Eventually.of_forall fun w => (hF w).aestronglyMeasurable)
    hiF hG (ae_of_all _ hLip) hBi hderiv).2
  have he (w : ℝ) : (∫ u, F w u) = CorrelatedPlanar.projectedDiff (laggedConstantLaw h) b w (-s) :=
    (laggedComplexFourier_integral _ _).symm.trans (fourier_laggedSuffix h b w s)
  have he' : (fun w => ∫ u, F w u) =
      (fun w => CorrelatedPlanar.projectedDiff (laggedConstantLaw h) b w (-s)) := funext he
  rw [he'] at H
  rw [laggedComplexFourier_integral]
  exact H.unique (CorrelatedPlanar.projectedDiff_hasDerivAt _ _ _ _)

def laggedSpaceAmplitude (e : Bool) (h : ℝ) (b : ℕ) (z u : ℝ) : ℂ :=
  if e then ((deriv (fun w => laggedSuffixIncrement h b w u) z : ℝ) : ℂ)
  else (laggedSuffixIncrement h b z u : ℂ)

theorem norm_laggedSpaceAmplitude_sq (e : Bool) (h : ℝ) (b : ℕ) (z u : ℝ) :
    ‖laggedSpaceAmplitude e h b z u‖^2 = laggedSpaceEnergy e h b u z := by
  cases e <;> simp [laggedSpaceAmplitude,laggedSpaceEnergy,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem fourier_laggedSpaceAmplitude (e : Bool) (h : ℝ) (b : ℕ) {z : ℝ}
    (hz : z ∈ Ioo 0 1) (s : ℝ) :
    𝓕 (laggedSpaceAmplitude e h b z) s =
      if e then CorrelatedPlanar.projectedGrad (laggedConstantLaw h) b z (-s)
      else CorrelatedPlanar.projectedDiff (laggedConstantLaw h) b z (-s) := by
  cases e
  · exact fourier_laggedSuffix h b z s
  · exact fourier_laggedSuffix_deriv h b hz s

end Favard
