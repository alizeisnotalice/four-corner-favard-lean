import Favard.TriplePatternsChart

/-! The global angular and spatial unsigned cubic in the paper's normalized
coordinate z=t/(1+t), integrated over any measurable subset of the basic band. -/
noncomputable section
open MeasureTheory Set Filter
namespace Favard.TriplePatterns
open TripleGeometry

def bandSlope (z : ℝ) := z/(1-z)

def bandTest (J : Set ℝ) (a : ℝ × ℝ × ℝ × ℝ) :=
  J.indicator (fun _ => (1:ℝ)) a.1 * indicatorTest a

theorem slope_facts {z : ℝ} (h : z ∈ Icc (1/3:ℝ) (1/2)) :
    1/2 ≤ bandSlope z ∧ bandSlope z ≤ 1 ∧ normShift (bandSlope z)=3*z := by
  have hz : 0 < 1-z := by linarith [h.2]
  have ht : 0 ≤ bandSlope z := div_nonneg (by linarith [h.1]) hz.le
  have hd : 1+bandSlope z ≠ 0 := by linarith
  refine ⟨(le_div_iff₀ hz).2 (by linarith [h.1]),(div_le_iff₀ hz).2 (by linarith [h.2]),?_⟩
  apply (div_eq_iff hd).2
  unfold bandSlope
  field_simp [hz.ne']
  ring

private theorem measurable_bandTest {J : Set ℝ} (hJ : MeasurableSet J) :
    Measurable (bandTest J) :=
  ((measurable_const.indicator hJ).comp measurable_fst).mul measurable_indicatorTest

private theorem bandTest_support (J : Set ℝ) (z a b c : ℝ)
    (h : (a,c) ∉ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) : bandTest J (z,a,b,c)=0 := by
  simp only [bandTest,indicatorTest_support z a b c h,mul_zero]

private theorem integrable_test {j s : ℕ} (w : Pattern j s) {J : Set ℝ} (hJ : MeasurableSet J) :
    Integrable (patternTest w (bandTest J)) := by
  let X := digitAxis w.1
  let Y := digitAxis w.2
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
      (digitAxis_admissible w.1) (digitAxis_admissible w.2)).1.1
    exact lt_of_lt_of_le (by norm_num) hh
  have hinv := (inverse_chart (g := g) (q := q) (kernelScale_pos _) (kernelScale_pos _)
    L X Y hs).1
  have hM : Measurable (patternTest w (bandTest J)) := by
    unfold patternTest
    apply (measurable_bandTest hJ).comp
    dsimp [extreme,TripleGeometry.residual,project]
    fun_prop
  have hb (a : ℝ × ℝ × ℝ × ℝ) : ‖bandTest J a‖ ≤ 1 := by
    by_cases ha : a.1 ∈ J
    · rcases indicatorTest_cases a with hh|hh <;> simp [bandTest,ha,hh]
    · simp [bandTest,ha]
  have hi : IntegrableOn (patternTest w (bandTest J)) K :=
    Measure.integrableOn_of_bounded hK.measure_lt_top.ne hM.aestronglyMeasurable
      (M := 1) (Eventually.of_forall fun _ => hb _)
  apply hi.integrable_of_forall_notMem_eq_zero
  intro p hp
  apply bandTest_support
  intro hv
  exact hp ⟨extreme g q L X Y p,hv,hinv p⟩

/-- Normalized expected residual integral for one pair of split levels. -/
def normalizedChart (J : Set ℝ) (j s : ℕ) :=
  1/(16*kernelScale s)*((Fintype.card (Pattern j s) : ℝ)⁻¹ *
    ∑ w : Pattern j s, (S (kernelScale (j+1)) (digitAxis w.1) (digitAxis w.2))⁻¹ *
    ∫ v in Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, residualTest w (bandTest J) v)

/-- Fubini and the exact per-pattern change of variables for the original native chart. -/
theorem chart_integral_on (j s : ℕ) {J : Set ℝ} (hJ : MeasurableSet J)
    (hsub : J ⊆ Icc (1/3:ℝ) (1/2)) :
    IntegrableOn (fun z => ∫ x, chart j s (bandSlope z) x) J ∧
    (∫ z in J, ∫ x, chart j s (bandSlope z) x) = normalizedChart J j s := by
  let f (p : ℝ × ℝ) := ∑ w : Pattern j s, patternTest w (bandTest J) p
  have hf : Integrable f (volume.prod volume) :=
    integrable_finsetSum _ (fun w _ => integrable_test w hJ)
  let G (z : ℝ) := ∫ x, chart j s (bandSlope z) x
  have eqF (z x : ℝ) : f (z,x) =
      J.indicator (fun v => chart j s (bandSlope v) x) z := by
    by_cases hz : z ∈ J
    · rw [Set.indicator_of_mem hz,chart_eq_digit_sum j s (slope_facts (hsub hz)).2.2]
      exact Finset.sum_congr rfl fun w _ => by simp [patternTest,bandTest,hz]
    · simp [f,patternTest,bandTest,hz]
  have hG (z : ℝ) : (∫ x, f (z,x)) = J.indicator G z := by
    simp_rw [eqF]
    by_cases hz : z ∈ J <;> simp [hz,G]
  constructor
  · rw [← integrable_indicator_iff hJ]
    exact hf.integral_prod_left.congr (Eventually.of_forall hG)
  · change (∫ z in J, G z) = _
    rw [← integral_indicator hJ,← integral_congr_ae (Eventually.of_forall hG),← integral_prod f hf]
    change (∫ p : ℝ × ℝ, ∑ w : Pattern j s, patternTest w (bandTest J) p) = _
    rw [integral_finsetSum _ (fun w _ => integrable_test w hJ)]
    exact fixed_pattern_average j s (fun _ => bandTest J) (fun _ => measurable_bandTest hJ)
      (fun _ => bandTest_support J)

/-- Full normalized angular-spatial cubic, after subtracting the exact repeated-address
term. Every distinct triple appears with the twelve order/branch choices. -/
theorem cubic_integral_by_patterns (n : ℕ) {J : Set ℝ} (hJ : MeasurableSet J)
    (hsub : J ⊆ Icc (1/3:ℝ) (1/2)) :
    (∫ z in J, ((∫ x, Z n (bandSlope z) x ^ 3)-(3*energy n (bandSlope z)-2))) =
      12*∑ m ∈ Finset.range n, ∑ s ∈ Finset.range m, normalizedChart J (m-1-s) s := by
  have h (z : ℝ) (hz : z ∈ J) :
      (∫ x, Z n (bandSlope z) x^3)-(3*energy n (bandSlope z)-2) =
      12*∑ m ∈ Finset.range n, ∑ s ∈ Finset.range m, ∫ x, chart (m-1-s) s (bandSlope z) x := by
    have ht := slope_facts (hsub hz)
    rw [cubic_by_split n ht.1 ht.2.1]
    ring
  rw [setIntegral_congr_fun hJ h,integral_const_mul]
  congr 1
  have hi (m s : ℕ) := (chart_integral_on (m-1-s) s hJ hsub).1
  rw [integral_finsetSum _ (fun m _ => integrable_finsetSum _ (fun s _ => hi m s))]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum _ (fun s _ => hi m s)]
  exact Finset.sum_congr rfl fun s _ => (chart_integral_on _ _ hJ hsub).2

end Favard.TriplePatterns
