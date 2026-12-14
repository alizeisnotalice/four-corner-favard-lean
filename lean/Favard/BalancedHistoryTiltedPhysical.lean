import Favard.BalancedHistoryTiltedFourier
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! Physical-space and angular-derivative Plancherel for endpoint tilted suffixes. -/
noncomputable section
open MeasureTheory Set Finset Filter
open scoped FourierTransform Topology NNReal
namespace Favard.TiltedPositiveAngular
open BalancedSchedule CorrelatedPlanar
set_option maxHeartbeats 1200000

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

private theorem run_endpoint_joint (h : ℤ) (n : ℕ) :
    Continuous (fun p : ℝ × ℝ => run p.1 (List.replicate n h) tent p.2) := by
  simp_rw [run_endpoint_tent]
  unfold scaledTent projectedCenter tent
  fun_prop

theorem tiltedFrozenIncrement_continuous (h : ℤ) (n : ℕ) :
    Continuous (fun p : ℝ × ℝ => tiltedFrozenIncrement h n p.1 p.2) :=
  (run_endpoint_joint h (n+1)).sub (run_endpoint_joint h n)

private theorem run_endpoint_param_lip (h : ℤ) (n : ℕ) :
    ∃ K : ℝ≥0, ∀ x, LipschitzWith K (fun U => run U (List.replicate n h) tent x) := by
  let T := (4:ℝ)^n
  let B (w : Word n) := ((center false n w-center true n w)/3)
  let C (w : Word n) := CorrelatedPlanar.wordWeight (endpointLaw h) n w*T^2*|B w|
  have hT : 0 ≤ T := by dsimp [T]; positivity
  refine ⟨⟨∑ w, C w, sum_nonneg fun w _ => mul_nonneg
    (mul_nonneg (CorrelatedPlanar.wordWeight_nonneg (endpointLaw_probability h) n w) (sq_nonneg _)) (abs_nonneg _)⟩,
    fun x => LipschitzWith.of_dist_le_mul fun U V => ?_⟩
  change |run U (List.replicate n h) tent x-run V (List.replicate n h) tent x| ≤ (∑ w, C w)*|U-V|
  simp only [run_endpoint_tent, ← sum_sub_distrib, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro w _
  rw [← mul_sub, abs_mul,abs_of_nonneg (CorrelatedPlanar.wordWeight_nonneg (endpointLaw_probability h) n w)]
  rw [show C w * |U-V| = CorrelatedPlanar.wordWeight (endpointLaw h) n w*(T*(T*|B w| *|U-V|)) by
    dsimp only [C]; ring]
  apply mul_le_mul_of_nonneg_left _ (CorrelatedPlanar.wordWeight_nonneg (endpointLaw_probability h) n w)
  unfold scaledTent
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (4:ℝ)^n)]
  have he : (4:ℝ)^n*(x+projectedCenter n w U)-(4:ℝ)^n*(x+projectedCenter n w V) =
      T*B w*(U-V) := by simp only [projectedCenter,T,B]; ring
  exact (mul_le_mul_of_nonneg_left (tent_lipschitz _ _) hT).trans_eq (by
    rw [he, abs_mul, abs_mul, abs_of_nonneg hT])

theorem tiltedFrozenIncrement_param_lip (h : ℤ) (n : ℕ) :
    ∃ K : ℝ≥0, ∀ x, LipschitzWith K (fun U => tiltedFrozenIncrement h n U x) := by
  obtain ⟨K,hK⟩ := run_endpoint_param_lip h (n+1)
  obtain ⟨L,hL⟩ := run_endpoint_param_lip h n
  exact ⟨K+L,fun x => (hK x).sub (hL x)⟩

private theorem run_endpoint_off {U x : ℝ} (hU : U ∈ Set.Icc (0:ℝ) 3) (hx : 1 ≤ |x|) (P : List ℤ) :
    run U P tent x = 0 := by
  induction P generalizing x with
  | nil => simp only [run,tent,max_eq_right (sub_nonpos.mpr hx)]
  | cons h P ih =>
    unfold run tiltTransfer
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    have hstep (d : Fin 3) : |transferStep d| ≤ 1 := by
      fin_cases d <;> norm_num [transferStep]
    have hshift : |tiltShift U i j| ≤ 3 := by
      unfold tiltShift
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg hU.1,abs_of_nonneg (sub_nonneg.mpr hU.2)]
      nlinarith only [mul_le_mul_of_nonneg_right (hstep i) hU.1,
        mul_le_mul_of_nonneg_right (hstep j) (sub_nonneg.mpr hU.2)]
    have ht := abs_sub_abs_le_abs_sub (4*x:ℝ) (-tiltShift U i j)
    rw [abs_neg,sub_neg_eq_add,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)] at ht
    have hs : 1 ≤ |4*x+tiltShift U i j| := by linarith
    rw [ih hs,mul_zero]

theorem tiltedFrozenIncrement_off (h : ℤ) (n : ℕ) {U x : ℝ}
    (hU : U ∈ Set.Icc (0:ℝ) 3) (hx : 1 ≤ |x|) : tiltedFrozenIncrement h n U x = 0 := by
  simp [tiltedFrozenIncrement,run_endpoint_off hU hx]

private theorem ae_run_endpoint_param_diff (h : ℤ) (n : ℕ) (U : ℝ) :
    ∀ᵐ x : ℝ, DifferentiableAt ℝ (fun V => run V (List.replicate n h) tent x) U := by
  let T := (4:ℝ)^n
  have hT : T ≠ 0 := by dsimp [T]; positivity
  have hterm (w : Word n) : ∀ᵐ x : ℝ, DifferentiableAt ℝ
      (fun V => scaledTent T (x+projectedCenter n w V)) U := by
    have hoff (r : ℝ) : ∀ᵐ x : ℝ, T*(x+projectedCenter n w U) ≠ r := by
      filter_upwards [volume.ae_ne (r/T-projectedCenter n w U)] with x hx
      intro he
      apply hx
      have := (eq_div_iff hT).mpr ((mul_comm _ _).trans he)
      linarith
    filter_upwards [hoff (-1),hoff 0,hoff 1] with x h₁ h₂ h₃
    exact ((differentiableAt_tent_off h₁ h₂ h₃).comp U
      (show DifferentiableAt ℝ (fun V => T*(x+projectedCenter n w V)) U by
        unfold projectedCenter; fun_prop)).const_mul T
  filter_upwards [ae_all_iff.mpr hterm] with x hx
  simp_rw [run_endpoint_tent]
  exact DifferentiableAt.fun_sum fun w _ => (hx w).const_mul _

private def complexIncrement (h : ℤ) (n : ℕ) (U x : ℝ) : ℂ :=
  tiltedFrozenIncrement h n U x

theorem ae_endpointIncrement_param_deriv (h : ℤ) (n : ℕ) (U : ℝ) :
    ∀ᵐ x : ℝ, HasDerivAt (fun V => complexIncrement h n V x)
      ((deriv (fun V => tiltedFrozenIncrement h n V x) U : ℝ) : ℂ) U := by
  filter_upwards [ae_run_endpoint_param_diff h (n+1) U,ae_run_endpoint_param_diff h n U] with x ha hb
  exact (ha.sub hb).hasDerivAt.ofReal_comp

private theorem fourier_eq_atom_integral (f : ℝ → ℂ) (s : ℝ) :
    𝓕 f s = ∫ x, fourierAtom x s * f x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine congrArg (fun h : ℝ → ℂ => ∫ x, h x) ?_
  funext x
  simp only [fourierAtom, phaseRate, smul_eq_mul]
  congr 2
  push_cast
  ring

def endpointSymbolDiff (h : ℤ) (n : ℕ) (U s : ℝ) : ℂ :=
  endpointSymbol h (n+1) U s-endpointSymbol h n U s

private theorem one_le_abs_of_off {x : ℝ} (hx : x ∉ Icc (-1:ℝ) 1) : 1 ≤ |x| :=
  le_of_not_gt fun h => hx ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩

private theorem fourier_endpointIncrement (h : ℤ) (n : ℕ) {U : ℝ} (hU : U ∈ Set.Icc (0:ℝ) 3) (s : ℝ) :
    𝓕 (fun x => complexIncrement h n U x) s = endpointSymbolDiff h n U s := by
  have hi (k : ℕ) : Integrable (fun x => (run U (List.replicate k h) tent x:ℂ)) :=
    (Complex.continuous_ofReal.comp ((run_endpoint_joint h k).comp
      (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a:=(-1:ℝ)) (b:=1)) (fun _ hx => by
        simp [run_endpoint_off hU (one_le_abs_of_off hx)]))
  rw [endpointSymbolDiff,← fourier_run_endpoint_tent,← fourier_run_endpoint_tent]
  simp only [Real.fourier_eq,complexIncrement,tiltedFrozenIncrement,Complex.ofReal_sub,smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff s).mpr (hi _))
    ((Real.fourierIntegral_convergent_iff s).mpr (hi _))

private theorem measurable_endpointIncrement_complex_deriv (h : ℤ) (n : ℕ) :
    Measurable (fun p : ℝ × ℝ => deriv (fun V => complexIncrement h n V p.1) p.2) := by
  have hc : Continuous (fun p : ℝ × ℝ => tiltedFrozenIncrement h n p.2 p.1) :=
    show Continuous ((fun p : ℝ × ℝ => tiltedFrozenIncrement h n p.1 p.2) ∘ Prod.swap) from
      (tiltedFrozenIncrement_continuous h n).comp continuous_swap
  have hc' : Continuous (Function.uncurry (fun x U => complexIncrement h n U x)) :=
    Complex.continuous_ofReal.comp hc
  exact measurable_deriv_with_param hc'

private def endpointDerivBox (K : ℝ≥0) (x : ℝ) : ℝ :=
  (Icc (-1:ℝ) 1).indicator (fun _ => (K:ℝ)) x

private theorem endpointDerivBox_nonneg (K : ℝ≥0) (x : ℝ) : 0 ≤ endpointDerivBox K x :=
  indicator_nonneg (fun _ _ => K.coe_nonneg) _

private theorem endpointIncrement_box_lip (h : ℤ) (n : ℕ) :
    ∃ K : ℝ≥0, ∀ x, LipschitzOnWith (Real.nnabs (endpointDerivBox K x))
      (fun U => complexIncrement h n U x) (Ioo (0:ℝ) 3) := by
  obtain ⟨K,hK⟩ := tiltedFrozenIncrement_param_lip h n
  refine ⟨K,fun x => ?_⟩
  by_cases hx : x ∈ Icc (-1:ℝ) 1
  · apply LipschitzOnWith.of_dist_le_mul
    intro U _ V _
    simpa [complexIncrement, dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,endpointDerivBox,hx]
      using (hK x).dist_le_mul U V
  · apply LipschitzOnWith.of_dist_le_mul
    intro U hU V hV
    unfold complexIncrement
    rw [tiltedFrozenIncrement_off h n (Ioo_subset_Icc_self hU) (one_le_abs_of_off hx),
      tiltedFrozenIncrement_off h n (Ioo_subset_Icc_self hV) (one_le_abs_of_off hx),dist_self]
    positivity

private theorem memLp_endpointIncrement_param_deriv (h : ℤ) (n : ℕ) {U : ℝ} (hU : U ∈ Set.Ioo (0:ℝ) 3)
    (p : ENNReal) : MemLp (fun x => deriv (fun V => complexIncrement h n V x) U) p := by
  obtain ⟨K,hK⟩ := endpointIncrement_box_lip h n
  have hbox : MemLp (endpointDerivBox K) p := memLp_indicator_const p measurableSet_Icc.nullMeasurableSet
    (K:ℝ) (Or.inr measure_Icc_lt_top.ne)
  apply hbox.mono' (((measurable_endpointIncrement_complex_deriv h n).comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
  exact Eventually.of_forall fun x => by
    simpa [Real.coe_nnabs,abs_of_nonneg (endpointDerivBox_nonneg K x)] using
      norm_deriv_le_of_lipschitzOn (isOpen_Ioo.mem_nhds hU) (hK x)

private theorem fourier_deriv_endpointIncrement (h : ℤ) (n : ℕ) {U : ℝ} (hU : U ∈ Set.Ioo (0:ℝ) 3) (s : ℝ) :
    𝓕 (fun x => deriv (fun V => complexIncrement h n V x) U) s =
      deriv (fun V => endpointSymbolDiff h n V s) U := by
  obtain ⟨K,hK⟩ := endpointIncrement_box_lip h n
  let F (V x : ℝ) := fourierAtom x s * complexIncrement h n V x
  let G (x : ℝ) := fourierAtom x s * deriv (fun V => complexIncrement h n V x) U
  have hat : Continuous (fun x => fourierAtom x s) := by unfold fourierAtom phaseRate; fun_prop
  have hcont (V : ℝ) : Continuous (F V) := by
    have hCV : Continuous ((fun p : ℝ × ℝ => tiltedFrozenIncrement h n p.1 p.2) ∘ (fun x : ℝ => (V,x))) :=
      (tiltedFrozenIncrement_continuous h n).comp ((continuous_const (y:=V)).prodMk continuous_id)
    exact hat.mul (Complex.continuous_ofReal.comp hCV)
  have hmeas : AEStronglyMeasurable G volume := hat.aestronglyMeasurable.mul
    (((measurable_endpointIncrement_complex_deriv h n).comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
  have hi : Integrable (F U) := (hcont U).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a:=(-1:ℝ)) (b:=1)) (fun _ hx => by
      simp [F,complexIncrement,tiltedFrozenIncrement_off h n (Ioo_subset_Icc_self hU) (one_le_abs_of_off hx)]))
  have hdiff : ∀ᵐ x : ℝ, HasDerivAt (fun V => F V x) (G x) U := by
    filter_upwards [ae_endpointIncrement_param_deriv h n U] with x hx
    dsimp only [F,G]
    rw [hx.deriv]
    exact hx.const_mul _
  have hb : Integrable (endpointDerivBox K) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  have hD := hasDerivAt_integral_of_dominated_loc_of_lip (F := F) (F' := G)
    (bound := endpointDerivBox K) (isOpen_Ioo.mem_nhds hU)
    (Eventually.of_forall fun V => (hcont V).aestronglyMeasurable) hi hmeas
    (Eventually.of_forall fun x => LipschitzOnWith.of_dist_le_mul fun a ha b hb => by
      simpa only [F,dist_eq_norm,← mul_sub,norm_mul,norm_fourierAtom,one_mul]
        using! (hK x).dist_le_mul a ha b hb) hb hdiff
  have he : (fun V => endpointSymbolDiff h n V s) =ᶠ[𝓝 U] (fun V => ∫ x, F V x) := by
    filter_upwards [isOpen_Ioo.mem_nhds hU] with V hV
    rw [← fourier_endpointIncrement h n (Ioo_subset_Icc_self hV),fourier_eq_atom_integral]
  rw [fourier_eq_atom_integral,he.deriv_eq,hD.2.deriv]

theorem endpointIncrement_plancherel (h : ℤ) (n : ℕ) {U : ℝ} (hU : U ∈ Set.Icc (0:ℝ) 3) :
    (∫ x, (tiltedFrozenIncrement h n U x)^2) = ∫ s, ‖endpointSymbolDiff h n U s‖^2 := by
  have hcR : Continuous ((fun p : ℝ × ℝ => tiltedFrozenIncrement h n p.1 p.2) ∘ (fun x : ℝ => (U,x))) :=
    (tiltedFrozenIncrement_continuous h n).comp ((continuous_const (y:=U)).prodMk continuous_id)
  have hc : Continuous (fun x => complexIncrement h n U x) := Complex.continuous_ofReal.comp hcR
  have hs := HasCompactSupport.intro (f := fun x => complexIncrement h n U x)
    (isCompact_Icc (a:=(-1:ℝ)) (b:=1)) (fun _ hx => by simp [complexIncrement,tiltedFrozenIncrement_off h n hU (one_le_abs_of_off hx)])
  simp_rw [← fourier_endpointIncrement h n hU]
  simpa only [complexIncrement, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    (classicalFourier_energy (hc.integrable_of_hasCompactSupport hs) (hc.memLp_of_hasCompactSupport hs)).symm

theorem endpointIncrement_deriv_plancherel (h : ℤ) (n : ℕ) {U : ℝ} (hU : U ∈ Set.Ioo (0:ℝ) 3) :
    (∫ x, (deriv (fun V => tiltedFrozenIncrement h n V x) U)^2) =
      ∫ s, ‖deriv (fun V => endpointSymbolDiff h n V s) U‖^2 := by
  simp_rw [← fourier_deriv_endpointIncrement h n hU]
  refine Eq.trans ?_ (classicalFourier_energy
    (memLp_one_iff_integrable.mp (memLp_endpointIncrement_param_deriv h n hU 1))
    (memLp_endpointIncrement_param_deriv h n hU 2)).symm
  apply integral_congr_ae
  filter_upwards [ae_endpointIncrement_param_deriv h n U] with x hx
  rw [hx.deriv,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem fourier_endpointIncrement_integrable (e : Bool) (h : ℤ) (n : ℕ) {U : ℝ}
    (hU : U ∈ Set.Ioo (0:ℝ) 3) :
    Integrable (fun s => if e then ‖deriv (fun V => endpointSymbolDiff h n V s) U‖^2
      else ‖endpointSymbolDiff h n U s‖^2) := by
  cases e
  · have hcR : Continuous ((fun p : ℝ × ℝ => tiltedFrozenIncrement h n p.1 p.2) ∘ (fun x : ℝ => (U,x))) :=
      (tiltedFrozenIncrement_continuous h n).comp ((continuous_const (y:=U)).prodMk continuous_id)
    have hc : Continuous (fun x => complexIncrement h n U x) := Complex.continuous_ofReal.comp hcR
    have hs := HasCompactSupport.intro (f := fun x => complexIncrement h n U x)
      (isCompact_Icc (a:=(-1:ℝ)) (b:=1)) (fun _ hx => by
        simp [complexIncrement,tiltedFrozenIncrement_off h n (Ioo_subset_Icc_self hU) (one_le_abs_of_off hx)])
    simp only [← fourier_endpointIncrement h n (Ioo_subset_Icc_self hU)]
    have hp : MemLp (𝓕 (fun x => complexIncrement h n U x)) 2 :=
      (memLp_congr_ae (classicalFourier_ae_eq_L2 (hc.integrable_of_hasCompactSupport hs)
        (hc.memLp_of_hasCompactSupport hs))).mpr (Lp.memLp _)
    exact hp.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  · simp only [ite_true,← fourier_deriv_endpointIncrement h n hU]
    have hp : MemLp (𝓕 (fun x => deriv (fun V => complexIncrement h n V x) U)) 2 :=
      (memLp_congr_ae (classicalFourier_ae_eq_L2
        (memLp_one_iff_integrable.mp (memLp_endpointIncrement_param_deriv h n hU 1))
        (memLp_endpointIncrement_param_deriv h n hU 2))).mpr (Lp.memLp _)
    exact hp.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)

open scoped ComplexConjugate in
private theorem fourier_norm_even_of_ae_real {f : ℝ → ℂ}
    (hf : ∀ᵐ x : ℝ, conj (f x) = f x) : Function.Even (fun s => ‖𝓕 f s‖) := by
  intro s
  have hφ (x : ℝ) : conj (fourierAtom x s) = fourierAtom x (-s) := by
    unfold fourierAtom phaseRate
    rw [← Complex.exp_conj]
    congr 1
    change conj (((-2*Real.pi*x:ℝ):ℂ)*Complex.I*(s:ℂ)) =
      ((-2*Real.pi*x:ℝ):ℂ)*Complex.I*((-s:ℝ):ℂ)
    rw [map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
    ring
  change ‖𝓕 f (-s)‖ = ‖𝓕 f s‖
  rw [show 𝓕 f (-s) = conj (𝓕 f s) by
    rw [fourier_eq_atom_integral,fourier_eq_atom_integral,← integral_conj]
    apply integral_congr_ae
    filter_upwards [hf] with x hx
    rw [map_mul,hφ,hx]]
  exact RCLike.norm_conj _

open scoped ComplexConjugate in
theorem fourier_endpointIncrement_even (e : Bool) (h : ℤ) (n : ℕ) {U : ℝ}
    (hU : U ∈ Set.Ioo (0:ℝ) 3) :
    Function.Even (fun s => if e then ‖deriv (fun V => endpointSymbolDiff h n V s) U‖^2
      else ‖endpointSymbolDiff h n U s‖^2) := by
  intro s
  cases e
  · simp only [← fourier_endpointIncrement h n (Ioo_subset_Icc_self hU)]
    exact congrArg (· ^ 2) (fourier_norm_even_of_ae_real (f:=fun x => complexIncrement h n U x)
      (Eventually.of_forall fun x => Complex.conj_ofReal _) s)
  · simp only [ite_true,← fourier_deriv_endpointIncrement h n hU]
    apply congrArg (· ^ 2)
    apply fourier_norm_even_of_ae_real _ s
    filter_upwards [ae_endpointIncrement_param_deriv h n U] with x hx
    rw [hx.deriv,Complex.conj_ofReal]

end Favard.TiltedPositiveAngular
