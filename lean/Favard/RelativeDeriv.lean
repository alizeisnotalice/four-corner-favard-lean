import Favard.FrozenTransform
import Favard.FrozenPlancherel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! Angular differentiation of the finite physical-space kernel at fixed spatial
coordinate. We first discard the finitely many translated spatial breakpoints
at each fixed parameter. The Fourier phase is independent of that parameter. -/

noncomputable section
open MeasureTheory Set Finset Filter
open scoped FourierTransform Topology NNReal
namespace Favard

private theorem differentiableAt_tent_off {y : ℝ} (ha : y ≠ -1) (hb : y ≠ 0) (hc : y ≠ 1) :
    DifferentiableAt ℝ tent y := by
  have hh : |y| ≠ 1 := fun h => (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h |>.elim hc ha
  rcases lt_or_gt_of_ne hh with h | h
  · have he : tent =ᶠ[𝓝 y] (fun u : ℝ => 1-|u|) := by
      filter_upwards [continuous_abs.continuousAt.eventually_lt (continuousAt_const) h] with u hu
      exact max_eq_left (sub_nonneg.mpr hu.le)
    exact ((show DifferentiableAt ℝ (fun _ : ℝ => (1:ℝ)) y by fun_prop).sub (differentiableAt_abs hb)).congr_of_eventuallyEq he
  · have he : tent =ᶠ[𝓝 y] (fun _ : ℝ => (0:ℝ)) := by
      filter_upwards [(continuousAt_const).eventually_lt continuous_abs.continuousAt h] with u hu
      exact max_eq_right (sub_nonpos.mpr hu.le)
    exact (show DifferentiableAt ℝ (fun _ : ℝ => (0:ℝ)) y by fun_prop).congr_of_eventuallyEq he

private theorem ae_frozenTail_param_diff (l : ℕ) (z : ℝ) :
    ∀ᵐ x : ℝ, DifferentiableAt ℝ (fun w => frozenTail l w x) z := by
  let T := (4:ℝ)^l
  have hT : T ≠ 0 := by dsimp [T]; positivity
  have hterm (a b : ℝ) : ∀ᵐ x : ℝ, DifferentiableAt ℝ
      (fun w => scaledTent T (x+(1-w)*a+w*b)) z := by
    have hoff (r : ℝ) : ∀ᵐ x : ℝ, T*(x+(1-z)*a+z*b) ≠ r := by
      filter_upwards [volume.ae_ne (r/T-(1-z)*a-z*b)] with x hx
      intro he
      apply hx
      have := (eq_div_iff hT).mpr ((mul_comm _ _).trans he)
      linarith
    filter_upwards [hoff (-1), hoff 0, hoff 1] with x h₁ h₂ h₃
    exact ((differentiableAt_tent_off h₁ h₂ h₃).comp z
      (show DifferentiableAt ℝ (fun w => T*(x+(1-w)*a+w*b)) z by fun_prop)).const_mul T
  have hs : ∀ᵐ x : ℝ, ∀ v w : DifferenceWord l, DifferentiableAt ℝ
      (fun y => scaledTent T (x+(1-y)*differencePrefix v+y*differencePrefix w)) z :=
    ae_all_iff.mpr fun v => ae_all_iff.mpr fun w => hterm _ _
  filter_upwards [hs] with x hx
  exact (DifferentiableAt.fun_sum fun v _ => DifferentiableAt.fun_sum fun w _ => hx v w).const_mul _

theorem ae_frozenTailDiff_param_deriv_ofReal (l : ℕ) (z : ℝ) :
    ∀ᵐ x : ℝ, HasDerivAt (fun w => frozenTailDiff l w x)
      ((deriv (fun w => frozenTail (l+1) w x - frozenTail l w x) z : ℝ) : ℂ) z := by
  filter_upwards [ae_frozenTail_param_diff (l+1) z, ae_frozenTail_param_diff l z] with x ha hb
  exact (ha.sub hb).hasDerivAt.ofReal_comp

private theorem frozenTail_param_bound (l : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x z w : ℝ, |frozenTail l z x - frozenTail l w x| ≤ K*|z-w| := by
  let T := (4:ℝ)^l
  let k := kernelScale l ^ 2
  let C (v w : DifferenceWord l) := T*T*|differencePrefix w - differencePrefix v|
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hk : 0 ≤ k := sq_nonneg _
  refine ⟨k * ∑ v, ∑ w, C v w, by dsimp [C,k,T]; positivity, ?_⟩
  intro x z w
  let g (v q : DifferenceWord l) (r : ℝ) :=
    scaledTent T (x + (1-r)*differencePrefix v + r*differencePrefix q)
  have hterm (v q : DifferenceWord l) : |g v q z - g v q w| ≤ C v q * |z-w| := by
    let a := differencePrefix v
    let b := differencePrefix q
    change |T * tent (T*(x+(1-z)*a+z*b)) - T * tent (T*(x+(1-w)*a+w*b))| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg hT]
    apply (mul_le_mul_of_nonneg_left (tent_lipschitz _ _) hT).trans
    rw [show T*(x+(1-z)*a+z*b)-T*(x+(1-w)*a+w*b) = T*(b-a)*(z-w) by ring,
      abs_mul, abs_mul, abs_of_nonneg hT]
    exact le_of_eq (by dsimp [C,a,b]; ring)
  change |k*(∑ v, ∑ q, g v q z) - k*(∑ v, ∑ q, g v q w)| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg hk, sub_eq_add_neg]
  simp only [← sub_eq_add_neg, ← sum_sub_distrib, mul_assoc, sum_mul]
  apply mul_le_mul_of_nonneg_left _ hk
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => hterm v q))

theorem frozenTailDiff_param_lip (l : ℕ) :
    ∃ K : ℝ≥0, ∀ x, LipschitzWith K (fun z => frozenTailDiff l z x) := by
  obtain ⟨A,hA,ha⟩ := frozenTail_param_bound (l+1)
  obtain ⟨B,hB,hb⟩ := frozenTail_param_bound l
  refine ⟨⟨A+B,add_nonneg hA hB⟩, fun x => LipschitzWith.of_dist_le_mul fun z w => ?_⟩
  simp only [frozenTailDiff, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [show (frozenTail (l+1) z x - frozenTail l z x) - (frozenTail (l+1) w x - frozenTail l w x)
    = (frozenTail (l+1) z x - frozenTail (l+1) w x) - (frozenTail l z x - frozenTail l w x) by ring]
  exact (abs_sub _ _).trans ((add_le_add (ha x z w) (hb x z w)).trans_eq (add_mul A B _).symm)

/-- Joint measurability in the spatial coordinate and the point of differentiation. -/
theorem measurable_frozenTailDiff_param_deriv (l : ℕ) :
    Measurable (fun p : ℝ × ℝ => deriv (fun w => frozenTailDiff l w p.1) p.2) := by
  apply measurable_deriv_with_param (f := fun x w => frozenTailDiff l w x)
  unfold Function.uncurry frozenTailDiff frozenTail scaledTent tent
  fun_prop

private def derivBox (K : ℝ≥0) (x : ℝ) : ℝ := (Icc (-2:ℝ) 2).indicator (fun _ => (K:ℝ)) x

private theorem derivBox_nonneg (K : ℝ≥0) (x : ℝ) : 0 ≤ derivBox K x :=
  indicator_nonneg (fun _ _ => K.coe_nonneg) _

private theorem frozenTailDiff_box_lip (l : ℕ) :
    ∃ K : ℝ≥0, ∀ x, LipschitzOnWith (Real.nnabs (derivBox K x))
      (fun z => frozenTailDiff l z x) (Ioo (0:ℝ) 1) := by
  obtain ⟨K,hK⟩ := frozenTailDiff_param_lip l
  refine ⟨K,fun x => ?_⟩
  by_cases hx : x ∈ Icc (-2:ℝ) 2
  · simpa [derivBox, hx] using (hK x).lipschitzOnWith (s := Ioo (0:ℝ) 1)
  · refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
    rw [frozenTailDiff_off_Icc (Ioo_subset_Icc_self hz) hx,
      frozenTailDiff_off_Icc (Ioo_subset_Icc_self hw) hx, dist_self]
    positivity

theorem memLp_frozenTailDiff_param_deriv (l : ℕ) {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1)
    (p : ENNReal) : MemLp (fun x => deriv (fun w => frozenTailDiff l w x) z) p := by
  obtain ⟨K,hK⟩ := frozenTailDiff_box_lip l
  have hbox : MemLp (derivBox K) p := memLp_indicator_const p measurableSet_Icc.nullMeasurableSet
    (K:ℝ) (Or.inr measure_Icc_lt_top.ne)
  apply hbox.mono' (((measurable_frozenTailDiff_param_deriv l).comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
  exact Eventually.of_forall fun x => by
    simpa [Real.coe_nnabs, abs_of_nonneg (derivBox_nonneg K x)] using
      norm_deriv_le_of_lipschitzOn (isOpen_Ioo.mem_nhds hz) (hK x)

private theorem fourier_eq_atom_integral (f : ℝ → ℂ) (s : ℝ) :
    𝓕 f s = ∫ x, fourierAtom x s * f x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine congrArg (fun h : ℝ → ℂ => ∫ x, h x) ?_
  funext x
  simp only [fourierAtom, phaseRate, smul_eq_mul]
  congr 2
  push_cast
  ring

/-- All frequencies and all interior angles; the derivative is at fixed spatial coordinate. -/
theorem fourier_deriv_frozenTailDiff (l : ℕ) {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (s : ℝ) :
    𝓕 (fun x => deriv (fun w => frozenTailDiff l w x) z) s =
      deriv (fun w => frozenSymbol (l+1) w s - frozenSymbol l w s) z := by
  obtain ⟨K,hK⟩ := frozenTailDiff_box_lip l
  let F (w x : ℝ) := fourierAtom x s * frozenTailDiff l w x
  let G (x : ℝ) := fourierAtom x s * deriv (fun w => frozenTailDiff l w x) z
  have hat : Continuous (fun x => fourierAtom x s) := by unfold fourierAtom phaseRate; fun_prop
  have hcont (w : ℝ) : Continuous (F w) := hat.mul (continuous_frozenTailDiff l w)
  have hmeas : AEStronglyMeasurable G volume := hat.aestronglyMeasurable.mul
    (((measurable_frozenTailDiff_param_deriv l).comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
  have hi : Integrable (F z) := (hcont z).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := (-2:ℝ)) (b := 2)) (fun x hx => by
      simp [F,frozenTailDiff_off_Icc (Ioo_subset_Icc_self hz) hx]))
  have hdiff : ∀ᵐ x : ℝ, HasDerivAt (fun w => F w x) (G x) z := by
    filter_upwards [ae_frozenTailDiff_param_deriv_ofReal l z] with x hx
    exact hx.differentiableAt.hasDerivAt.const_mul _
  have hb : Integrable (derivBox K) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  have h := hasDerivAt_integral_of_dominated_loc_of_lip (F := F) (F' := G)
    (bound := derivBox K) (isOpen_Ioo.mem_nhds hz)
    (Eventually.of_forall fun w => (hcont w).aestronglyMeasurable) hi hmeas
    (Eventually.of_forall fun x => LipschitzOnWith.of_dist_le_mul fun a ha b hb => by
      simpa only [F, dist_eq_norm, ← mul_sub, norm_mul, norm_fourierAtom, one_mul]
        using! (hK x).dist_le_mul a ha b hb) hb hdiff
  have he : (fun w => frozenSymbol (l+1) w s - frozenSymbol l w s) =ᶠ[𝓝 z]
      (fun w => ∫ x, F w x) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
    rw [← fourier_frozenTail, ← fourier_frozenTail, ← fourier_frozenTailDiff l (Ioo_subset_Icc_self hw),
      fourier_eq_atom_integral]
  rw [fourier_eq_atom_integral, he.deriv_eq, h.2.deriv]

/-- Plancherel for the actual parameter derivative, without differentiating any moving prefix. -/
theorem frozenTailDiff_deriv_plancherel (l : ℕ) {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    (∫ x, ‖deriv (fun w => frozenTailDiff l w x) z‖^2) =
      ∫ s, ‖deriv (fun w => frozenSymbol (l+1) w s - frozenSymbol l w s) z‖^2 := by
  simp_rw [← fourier_deriv_frozenTailDiff l hz]
  exact (classicalFourier_energy (memLp_one_iff_integrable.mp (memLp_frozenTailDiff_param_deriv l hz 1))
    (memLp_frozenTailDiff_param_deriv l hz 2)).symm

/-- Real-valued form of the physical energy used in the angular Sobolev bound. -/
theorem frozenTailDiff_real_deriv_plancherel (l : ℕ) {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    (∫ x, (deriv (fun w => frozenTail (l+1) w x - frozenTail l w x) z)^2) =
      ∫ s, ‖deriv (fun w => frozenSymbol (l+1) w s - frozenSymbol l w s) z‖^2 := by
  rw [← frozenTailDiff_deriv_plancherel l hz]
  apply integral_congr_ae
  filter_upwards [ae_frozenTailDiff_param_deriv_ofReal l z] with x hx
  simp only [hx.deriv, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end Favard
