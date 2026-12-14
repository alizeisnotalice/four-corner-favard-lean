import Favard.SignedTripleMainSplit
import Favard.SignedTripleProjection
import Favard.SignedTripleTests
import Favard.SignedSpectrumFreeze

/-! The native ordered chart under its angular-spatial change of variables. -/
noncomputable section
open MeasureTheory Set Filter Finset
namespace Favard.SignedTripleMain
open TripleGeometry TriplePatterns

private def step (z : ℝ) (c : Bit × Bit) (x : ℝ) :=
  4*x-3*((1-z)*(c.1.val:ℝ)+z*(1-(c.2.val:ℝ)))

private def wordArg {n : ℕ} (z : ℝ) (p : Corners n) (x : ℝ) :=
  (x-project (1-kernelScale n) z (bitValue p.1.val) (bitValue p.2.val))/kernelScale n

private abbrev Quad (j s : ℕ) := Corners j × Corners s × Corners s × Corners (j+1+s)

private def patternEquiv (j s : ℕ) : Quad j s ≃ Pattern j s where
  toFun a := ((a.1.1,a.2.1.1,a.2.2.1.1,a.2.2.2.1),(a.1.2,a.2.1.2,a.2.2.1.2,a.2.2.2.2))
  invFun w := ((w.1.1,w.2.1),(w.1.2.1,w.2.2.1),(w.1.2.2.1,w.2.2.2.1),(w.1.2.2.2,w.2.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem coords {j s : ℕ} (a : Quad j s) (z x : ℝ) :
    let w := patternEquiv j s a
    let g := kernelScale (j+1)
    let q := kernelScale s
    let X := digitAxis w.1
    let Y := digitAxis w.2
    let L := 1-width g q
    wordArg z a.2.1 (step z (0,0) (wordArg z a.1 (step z (0,0) x))) =
      (extreme g q L X Y (z,x)).1 ∧
    wordArg z a.2.2.1 (step z (1,1) (wordArg z a.1 (step z (0,0) x))) =
      TripleGeometry.residual (width g q) x (project L z (X.second g) (Y.second g)) ∧
    wordArg z a.2.2.2 (step z (1,1) x) = (extreme g q L X Y (z,x)).2 := by
  have hs : kernelScale (j+1+s) = kernelScale (j+1)*kernelScale s := by simp [kernelScale,pow_add]
  dsimp [wordArg,step,extreme,TripleGeometry.residual,project,Axis.first,Axis.second,Axis.third,
    digitAxis,patternEquiv,width]
  rw [hs,kernelScale_succ]
  norm_num
  refine ⟨?_,?_,?_⟩ <;> field_simp [(kernelScale_pos j).ne',(kernelScale_pos s).ne'] <;> ring

private theorem expand_four {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → ℝ) (g : A → C → ℝ) (h : D → ℝ) :
    (∑ a, (∑ b, f a b)*(∑ c, g a c))*(∑ d, h d) =
      ∑ a, ∑ b, ∑ c, ∑ d, f a b*g a c*h d := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum Finset.univ (g a) (f a b),Finset.sum_mul]
  exact Finset.sum_congr rfl (fun c _ => Finset.mul_sum ..)


private theorem copy_words (n : ℕ) {z : ℝ} (hz : z < 1) (F : ℝ → ℝ) (x : ℝ) :
    copy n (bandSlope z) F x = ∑ p : Corners n, F (wordArg z p x) := by
  rw [copy_prefix_sum, ← Fin.sum_univ_eq_sum_range,
    ← (signedBitPairLabel n).sum_comp (fun i => F ((4:ℝ)^n*(x-prefixStart n i.val (bandSlope z))))]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp := signedBitPairLabel_start n hz p
  have he : prefixStart n (signedBitPairLabel n p).val (bandSlope z) =
      project (1-kernelScale n) z (bitValue p.1.val) (bitValue p.2.val) := by
    unfold project bandSlope mixed at *
    linarith
  rw [he]
  congr 1
  simp [wordArg,kernelScale,div_eq_mul_inv, inv_pow, mul_comm]

private theorem pulse_words (n : ℕ) {z : ℝ} (hz : z ∈ Icc (1/3:ℝ) (1/2)) (e : Bool) (x : ℝ) :
    pulse e n (bandSlope z) x =
      ∑ p : Corners n, signedResidualPulse e (chartPulseParameter z) (wordArg z p x) := by
  unfold pulse
  rw [slope_tilt_eq z hz]
  exact copy_words n (by linarith [hz.2]) _ x

def weightedPulseTest (W : ℝ → ℝ) (e f h : Bool) (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  W p.1 * chartPulseProduct e f h (chartPulseParameter p.1) p.2.1 p.2.2.1 p.2.2.2

private theorem chart_eq_pattern_sum (j s : ℕ) {z : ℝ} (hz : z ∈ Icc (1/3:ℝ) (1/2))
    (W : ℝ → ℝ) (e f h : Bool) (x : ℝ) :
    W z*chartAt e f h j s (bandSlope z) x =
      ∑ p : Pattern j s, patternTest p (weightedPulseTest W e f h) (z,x) := by
  let F (a : Quad j s) :=
    signedResidualPulse e (chartPulseParameter z)
      (wordArg z a.2.1 (step z (0,0) (wordArg z a.1 (step z (0,0) x)))) *
    signedResidualPulse f (chartPulseParameter z)
      (wordArg z a.2.2.1 (step z (1,1) (wordArg z a.1 (step z (0,0) x)))) *
    signedResidualPulse h (chartPulseParameter z) (wordArg z a.2.2.2 (step z (1,1) x))
  have he (a : Quad j s) :
      W z*F a = patternTest (patternEquiv j s a) (weightedPulseTest W e f h) (z,x) := by
    obtain ⟨h₁,h₂,h₃⟩ := coords a z x
    unfold F
    rw [h₁,h₂,h₃]
    rfl
  have hshift := (slope_facts hz).2.2
  have hl (y : ℝ) : left (bandSlope z) y = step z (0,0) y := by norm_num [left,step,hshift]
  have hr (y : ℝ) : right (bandSlope z) y = step z (1,1) y := by norm_num [right,step,hshift]; ring
  have hlt : z < 1 := by linarith [hz.2]
  trans ∑ a : Quad j s, W z*F a
  · unfold chartAt pairAt
    rw [copy_words j hlt]
    simp_rw [pulse_words _ hz, hl,hr]
    rw [expand_four,Finset.mul_sum]
    simp only [Quad,Fintype.sum_prod_type,F,Finset.mul_sum]
  · exact Fintype.sum_equiv (patternEquiv j s) _ _ he

private theorem measurable_weightedPulseTest {W : ℝ → ℝ} (hW : Measurable W) (e f h : Bool) :
    Measurable (weightedPulseTest W e f h) := by
  have hp : Measurable chartPulseParameter := by unfold chartPulseParameter; fun_prop
  have hf (e : Bool) (x : ℝ × ℝ × ℝ × ℝ → ℝ) (hx : Measurable x) :
      Measurable (fun p => signedResidualPulse e (chartPulseParameter p.1) (x p)) := by
    simpa only [Function.comp_def] using
      (measurable_signedPulse_joint e).comp ((hp.comp measurable_fst).prodMk hx)
  have h₁ := hf e (fun (p : ℝ × ℝ × ℝ × ℝ) => p.2.1) (measurable_fst.comp measurable_snd)
  have h₂ := hf f (fun (p : ℝ × ℝ × ℝ × ℝ) => p.2.2.1)
    (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have h₃ := hf h (fun (p : ℝ × ℝ × ℝ × ℝ) => p.2.2.2)
    (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hW' : Measurable (fun p : ℝ × ℝ × ℝ × ℝ => W p.1) := hW.comp measurable_fst
  change Measurable (fun p : ℝ × ℝ × ℝ × ℝ => W p.1 *
    (signedResidualPulse e (chartPulseParameter p.1) p.2.1 *
     signedResidualPulse f (chartPulseParameter p.1) p.2.2.1 *
     signedResidualPulse h (chartPulseParameter p.1) p.2.2.2))
  exact hW'.mul ((h₁.mul h₂).mul h₃)

private theorem weightedPulseTest_support {W : ℝ → ℝ}
    (hW : ∀ z ∉ Icc (1/3:ℝ) (1/2), W z = 0) (e f h : Bool) (z a b c : ℝ)
    (hv : (a,c) ∉ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) : weightedPulseTest W e f h (z,a,b,c) = 0 := by
  by_cases hz : z ∈ Icc (1/3:ℝ) (1/2)
  · have hp : chartPulseParameter z ≤ 1/4 := by unfold chartPulseParameter; linarith [hz.2]
    by_cases ha : a ∈ Icc (0:ℝ) 1
    · have hc : c ∉ Icc (0:ℝ) 1 := fun hh => hv ⟨ha,hh⟩
      simp only [weightedPulseTest, chartPulseProduct, signedResidualPulse_off h hp hc, mul_zero]
    · simp only [weightedPulseTest, chartPulseProduct, signedResidualPulse_off e hp ha, zero_mul, mul_zero]
  · simp only [weightedPulseTest,hW z hz,zero_mul]

/-- Exact normalization of the averaged signed three-residual chart. -/
def normalizedSignedChart (W : ℝ → ℝ) (e f h : Bool) (j s : ℕ) :=
  1/(16*kernelScale s)*((Fintype.card (Pattern j s):ℝ)⁻¹*
    ∑ p : Pattern j s, ∫ v in Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1,
      signedChartTest (kernelScale (j+1)) (kernelScale s) (digitAxis p.1) (digitAxis p.2) W e f h v)

private theorem weighted_pattern_integrable {W : ℝ → ℝ} (hW : Measurable W)
    (hW' : ∀ z ∉ Icc (1/3:ℝ) (1/2), W z=0) {M : ℝ} (hM : ∀ z, |W z| ≤ M)
    (e f h : Bool) {j s : ℕ} (p : Pattern j s) :
    Integrable (patternTest p (weightedPulseTest W e f h)) (volume.prod volume) := by
  let X := digitAxis p.1
  let Y := digitAxis p.2
  let g := kernelScale (j+1)
  let q := kernelScale s
  let L := 1-width g q
  let T := physical g q L X Y
  let K := T '' (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
  have hc : Continuous T := by
    change Continuous (fun v => physical g q L X Y v)
    unfold physical angle project
    fun_prop
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image hc
  have hs : 0 < S g X Y := by
    have hh := (parameter_bounds (scale_bounds j).1 (scale_bounds j).2
      (digitAxis_admissible p.1) (digitAxis_admissible p.2)).1.1
    exact lt_of_lt_of_le (by norm_num) hh
  have hinv := (inverse_chart (g := g) (q := q) (kernelScale_pos _) (kernelScale_pos _) L X Y hs).1
  have hmeas : Measurable (patternTest p (weightedPulseTest W e f h)) := by
    unfold patternTest
    apply (measurable_weightedPulseTest hW e f h).comp
    dsimp [extreme,TripleGeometry.residual,project]
    fun_prop
  have hb (v : ℝ × ℝ × ℝ × ℝ) : ‖weightedPulseTest W e f h v‖ ≤ M*27 := by
    simp only [weightedPulseTest, chartPulseProduct, Real.norm_eq_abs,abs_mul]
    have hb := signedResidualPulse_bound e (chartPulseParameter v.1) v.2.1
    have hc := signedResidualPulse_bound f (chartPulseParameter v.1) v.2.2.1
    have hd := signedResidualPulse_bound h (chartPulseParameter v.1) v.2.2.2
    refine (mul_le_mul (hM _) (mul_le_mul (mul_le_mul hb hc (abs_nonneg _) (by norm_num)) hd
      (abs_nonneg _) (by norm_num)) (by positivity) ((abs_nonneg (W v.1)).trans (hM v.1))).trans_eq ?_
    ring
  have hi : IntegrableOn (patternTest p (weightedPulseTest W e f h)) K (volume.prod volume) :=
    Measure.integrableOn_of_bounded hK.measure_lt_top.ne hmeas.aestronglyMeasurable
      (M := M*27) (Eventually.of_forall fun _ => hb _)
  apply hi.integrable_of_forall_notMem_eq_zero
  intro v hv
  apply weightedPulseTest_support hW'
  intro hu
  exact hv ⟨extreme g q L X Y v,hu,hinv v⟩

theorem integral_chartAt_eq_normalizedSignedChart {W : ℝ → ℝ} (hW : Measurable W)
    (hW' : ∀ z ∉ Icc (1/3:ℝ) (1/2), W z=0) {M : ℝ} (hM : ∀ z, |W z| ≤ M)
    (e f h : Bool) (j s : ℕ) :
    Integrable (fun z => W z*(∫ x, chartAt e f h j s (bandSlope z) x)) ∧
    (∫ z, W z*(∫ x, chartAt e f h j s (bandSlope z) x)) = normalizedSignedChart W e f h j s := by
  let F := weightedPulseTest W e f h
  let G (p : ℝ × ℝ) := ∑ u : Pattern j s, patternTest u F p
  have hF (u : Pattern j s) : Integrable (patternTest u F) (volume.prod volume) :=
    weighted_pattern_integrable hW hW' hM e f h u
  have hG : Integrable G (volume.prod volume) := integrable_finsetSum _ (fun u _ => hF u)
  have he (z x : ℝ) : G (z,x) = W z*chartAt e f h j s (bandSlope z) x := by
    by_cases hz : z ∈ Icc (1/3:ℝ) (1/2)
    · exact (chart_eq_pattern_sum j s hz W e f h x).symm
    · simp [G,F,patternTest,weightedPulseTest,hW' z hz]
  have hInt (z : ℝ) : (∫ x, G (z,x)) = W z*(∫ x, chartAt e f h j s (bandSlope z) x) := by
    simp_rw [he]
    rw [integral_const_mul]
  constructor
  · exact hG.integral_prod_left.congr (ae_of_all _ hInt)
  · rw [← integral_congr_ae (ae_of_all _ hInt),← integral_prod G hG]
    change (∫ p : ℝ × ℝ, ∑ u : Pattern j s, patternTest u F p ∂volume.prod volume) = _
    rw [integral_finsetSum _ (fun u _ => hF u), ← Measure.volume_eq_prod]
    rw [fixed_pattern_average j s (fun _ => F) (fun _ => measurable_weightedPulseTest hW e f h)
      (fun _ => weightedPulseTest_support hW' e f h)]
    unfold normalizedSignedChart
    congr 2
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun v => by
      unfold residualTest F signedChartTest weightedPulseTest
      ring

end Favard.SignedTripleMain
