import Favard.RefinedLateCells
import Favard.KernelWeak
import Favard.TentBound

/-! Transfer the angular square test to the original slope and bound the
uniform first moment of the original angular kernel. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

theorem refined_test_slope_of_angular {a b C : ℝ} (ha : 1/2≤a) (hab : a≤b) (hb : b≤1) {g u : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (a/(1+a)) (b/(1+b))))
    (hgn : ∀ z ∈ Icc (a/(1+a)) (b/(1+b)), 0≤g z)
    (he : ∀ t ∈ Icc a b, u t = g (t/(1+t)))
    (hTest : refinedTest (volume.restrict (Ioc (a/(1+a)) (b/(1+b)))) g C) :
    refinedTest (volume.restrict (Ioc a b)) u (4*C) := by
  have ha₀ : 0≤a := by linarith
  have hF : ContinuousOn (fun t : ℝ => t/(1+t)) (Icc a b) :=
    continuousOn_id.div (continuousOn_const.add continuousOn_id) (fun t ht => by
      change 1+t ≠ 0
      exact ne_of_gt (by linarith only [ht.1,ha]))
  have hU := hg.comp hF (fun _ ht => compact_slope_image_mem ha₀ ht)
  have hUi := (hU.intervalIntegrable_of_Icc (μ := volume) hab).1
  have hEq : (fun t => g (t/(1+t))) =ᵐ[volume.restrict (Ioc a b)] u :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ ht => (he _ (Ioc_subset_Icc_self ht)).symm)
  refine ⟨hUi.congr hEq,?_⟩
  change ∫ t in Ioc a b, u t ≤ 4*C
  rw [← integral_congr_ae hEq,← integral_Icc_eq_integral_Ioc]
  have h := (compact_slope_integral_compare ha hab hb hg hgn).2
  rw [integral_Icc_eq_integral_Ioc (x := a/(1+a)) (y := b/(1+b))] at h
  exact h.trans (mul_le_mul_of_nonneg_left hTest.2 (by norm_num))

theorem refined_slope_width {a b : ℝ} (ha : 1/2≤a) (hab : a≤b) (hb : b≤1) :
    b/(1+b)-a/(1+a) ≤ b-a ∧ b-a ≤ 4*(b/(1+b)-a/(1+a)) := by
  have ha₀ : 0<1+a := by linarith
  have hb₀ : 0<1+b := by linarith
  have he : b/(1+b)-a/(1+a) = (b-a)/((1+a)*(1+b)) := by
    field_simp [ha₀.ne',hb₀.ne']
    ring
  have hDen : 0 < (1+a)*(1+b) := mul_pos ha₀ hb₀
  have hDen₁ : 1 ≤ (1+a)*(1+b) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hDen₄ : (1+a)*(1+b) ≤ 4 := by
    exact (mul_le_mul (show 1+a ≤ 2 by linarith) (show 1+b ≤ 2 by linarith) hb₀.le
      (by norm_num : (0:ℝ)≤2)).trans_eq (by norm_num)
  rw [he]
  constructor
  · exact div_le_self (sub_nonneg.mpr hab) hDen₁
  · rw [← mul_div_assoc,le_div_iff₀ hDen]
    exact (mul_le_mul_of_nonneg_left hDen₄ (sub_nonneg.mpr hab)).trans_eq (by ring)

theorem refined_test_slope_cell {a b C : ℝ} (ha : 1/2≤a) (hab : a≤b) (hb : b≤1) (hC : 0≤C)
    {g u : ℝ → ℝ} (hg : ContinuousOn g (Icc (a/(1+a)) (b/(1+b))))
    (hgn : ∀ z ∈ Icc (a/(1+a)) (b/(1+b)), 0≤g z)
    (he : ∀ t ∈ Icc a b, u t = g (t/(1+t)))
    (hTest : refinedTest (volume.restrict (Ioc (a/(1+a)) (b/(1+b)))) g (C*(b/(1+b)-a/(1+a)))) :
    refinedTest (volume.restrict (Ioc a b)) u (4*C*(b-a)) := by
  obtain ⟨hI, h⟩ := refined_test_slope_of_angular ha hab hb hg hgn he hTest
  refine ⟨hI,h.trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (refined_slope_width ha hab hb).1 (by positivity)

private theorem refined_triangleKernel_nonneg (k : ℕ) (z : ℝ) : 0≤triangleKernel k z := by
  unfold triangleKernel kernelAverage
  exact mul_nonneg (by positivity [kernelScale_pos k]) (mul_nonneg (by positivity)
    (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => tent_nonneg _))))

theorem refined_triangleKernel_mass (k : ℕ) (a b : ℝ) :
    (∫ z in Ioc a b, triangleKernel k z) ≤ (1/16:ℝ) := by
  have hI : Integrable (triangleKernel k) := by
    simpa only [one_mul] using integrable_triangleKernel_mul k (continuous_const (y := (1:ℝ)))
  have hInt := setIntegral_le_integral (s := Ioc a b) hI (Filter.Eventually.of_forall (refined_triangleKernel_nonneg k))
  apply hInt.trans
  rw [integral_triangleKernel]
  have hA : kernelAverage k (fun a b => 1/(a+b)) ≤ kernelAverage k (fun _ _ => (1/4:ℝ)) := by
    unfold kernelAverage
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum
    intro x hx
    apply sum_le_sum
    intro y hy
    have hsum : 4 ≤ kernelA x + kernelB y :=
      by linarith only [(kernelA_mem_Icc x).1,(kernelB_mem_Icc y).1,kernelScale_pos k]
    exact one_div_le_one_div_of_le (by norm_num) hsum
  have he : kernelAverage k (fun _ _ => (1/4:ℝ)) = 1/4 := by
    have h := congrArg (fun y : ℝ => y*(1/4)) (kernelAverage_one k)
    unfold kernelAverage at h ⊢
    simp only [mul_assoc, Finset.sum_mul, one_mul] at h
    exact h
  rw [he] at hA
  linarith only [hA]

end Favard
#print axioms Favard.refined_test_slope_of_angular
#print axioms Favard.refined_test_slope_cell
#print axioms Favard.refined_triangleKernel_mass
