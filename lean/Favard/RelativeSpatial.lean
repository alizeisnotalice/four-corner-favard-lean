import Favard.ConditionalTail
import Mathlib.Algebra.Order.Chebyshev

/-! The actual frozen-tail difference and the spatial substitution on one bin. -/
noncomputable section
open Finset Set MeasureTheory
namespace Favard

/-- Real-valued version of the difference of the two frozen tails. -/
def relativeTail (b : ℕ) (z u : ℝ) : ℝ := frozenTail (b+1) z u - frozenTail b z u

/-- Terminal spatial argument of each labelled pair of prefixes. -/
def relativeArgument {m : ℕ} (w : DifferenceWord m × DifferenceWord m) (z : ℝ) : ℝ :=
  (kernelA w.1-(kernelA w.1+kernelB w.2)*z)/kernelScale m

theorem relativeTail_continuous (b : ℕ) : Continuous (fun p : ℝ × ℝ => relativeTail b p.1 p.2) := by
  unfold relativeTail frozenTail scaledTent tent
  fun_prop

theorem frozenTail_zero_of_one_le_abs (b : ℕ) {z u : ℝ} (hz : z ∈ Set.Icc 0 1) (hu : 1 ≤ |u|) :
    frozenTail b z u = 0 := by
  have hr := kernelScale_pos b
  have hT : 0 < (4:ℝ)^b := by positivity
  have hscale : (4:ℝ)^b * kernelScale b = 1 := by simp [kernelScale]
  have ht (v w : DifferenceWord b) :
      scaledTent ((4:ℝ)^b) (u+(1-z)*differencePrefix v + z*differencePrefix w) = 0 := by
    have hv := differencePrefix_bounds v
    have hw := differencePrefix_bounds w
    have h₁ := mul_le_mul_of_nonneg_left hv.1 (sub_nonneg.mpr hz.2)
    have h₂ := mul_le_mul_of_nonneg_left hw.1 hz.1
    have h₃ := mul_le_mul_of_nonneg_left hv.2 (sub_nonneg.mpr hz.2)
    have h₄ := mul_le_mul_of_nonneg_left hw.2 hz.1
    have harg : kernelScale b ≤ |u+(1-z)*differencePrefix v+z*differencePrefix w| := by
      rcases le_abs.mp hu with h|h
      · exact le_trans (by linarith) (le_abs_self _)
      · exact le_trans (by linarith) (neg_le_abs _)
    have hnorm := mul_le_mul_of_nonneg_left harg hT.le
    rw [hscale, ← abs_of_pos hT, ← abs_mul] at hnorm
    unfold scaledTent tent
    rw [max_eq_right (sub_nonpos.mpr hnorm), mul_zero]
  simp [frozenTail, ht]

/-- Any prefix active at one or more parameters in the given bin. -/
def relativeActive (m : ℕ) (I : Set ℝ) : Finset (DifferenceWord m × DifferenceWord m) := by
  classical
  exact univ.filter fun w => ∃ z ∈ I, |relativeArgument w z| < 1

theorem triangleKernel_diff_eq_active (m b : ℕ) {I : Set ℝ} (hI : I ⊆ Set.Icc 0 1) {z : ℝ}
    (hz : z ∈ I) :
    triangleKernel (m+b+1) z-triangleKernel (m+b) z =
      (kernelScale m/4)*∑ w ∈ relativeActive m I, relativeTail b z (relativeArgument w z) := by
  classical
  rw [show m+b+1=m+(b+1) by omega, triangleKernel_frozenTail_split m (b+1),
    triangleKernel_frozenTail_split m b]
  simp only [kernelAverage]
  have hr := (kernelScale_pos m).ne'
  rw [sum_subset (s₂ := univ) (f := fun w => relativeTail b z (relativeArgument w z)) (subset_univ (relativeActive m I)) (fun w _ hw => ?_)]
  · simp only [Fintype.sum_prod_type, relativeTail, relativeArgument, sum_sub_distrib]
    generalize (∑ x : DifferenceWord m, ∑ y : DifferenceWord m, frozenTail (b+1) z ((kernelA x-(kernelA x+kernelB y)*z)/kernelScale m)) = X
    generalize (∑ x : DifferenceWord m, ∑ y : DifferenceWord m, frozenTail b z ((kernelA x-(kernelA x+kernelB y)*z)/kernelScale m)) = Y
    field_simp
  · have hh : 1 ≤ |relativeArgument w z| := by
      by_contra! h
      exact hw (by simpa [relativeActive] using (⟨z,hz,h⟩ : ∃ z ∈ I, |relativeArgument w z| < 1))
    simp [relativeTail, frozenTail_zero_of_one_le_abs _ (hI hz) hh]

/-- The spatial Jacobian in the change of variable on one prefix. -/
theorem relativeArgument_integral_le {m : ℕ} (w : DifferenceWord m × DifferenceWord m)
    (I : Set ℝ) {M : ℝ → ℝ} (hM : Integrable M) (h₀ : ∀ u, 0 ≤ M u) :
    (∫ z in I, M (relativeArgument w z)) ≤ (kernelScale m/4)*(∫ u, M u) := by
  let q := kernelA w.1+kernelB w.2
  let r := kernelScale m
  have hr : 0 < r := kernelScale_pos _
  have hq : 4 ≤ q := by
    dsimp [q]; linarith [(kernelA_mem_Icc w.1).1,(kernelB_mem_Icc w.2).1, kernelScale_pos m]
  have hq₀ : 0 < q := by linarith
  have hi := integrable_parent_pullback hM (kernelA w.1) hq₀ hr
  have hscaled := setIntegral_le_integral hi (Filter.Eventually.of_forall
    (fun z => mul_nonneg (by positivity) (h₀ _))) (s := I)
  rw [integral_parent_pullback _ _ hq₀ hr,integral_const_mul] at hscaled
  change (∫ z in I, M ((kernelA w.1-q*z)/r)) ≤ (r/4)*∫ u, M u
  have h := mul_le_mul_of_nonneg_left hscaled (show 0 ≤ 4*r by positivity)
  have he : (4*r)*(1/(4*r)) = 1 := by field_simp
  rw [← mul_assoc, he, one_mul, ← mul_assoc] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg h₀))
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) hr.le]


/-- Finite Jensen on the active labels, normalized by a positive denominator. -/
theorem relative_jensen {ι : Type*} (S : Finset ι) (h : ι → ℝ) {a C D : ℝ}
    (ha : 0 ≤ a) (_hC : 0 ≤ C) (hD : 0 < D) (hN : a*S.card ≤ C*D) :
    (a*(∑ w ∈ S, h w)/D)^2 ≤ (C^2/S.card)*(∑ w ∈ S, h w^2) := by
  by_cases hn : S.card = 0
  · simp [Finset.card_eq_zero.mp hn]
  have hpos : (0:ℝ) < S.card := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := h)
  have hbound : (a*S.card/D)^2 ≤ C^2 :=
    pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hD).mpr hN) _
  have hmean : ((∑ w ∈ S, h w)/S.card)^2 ≤ (∑ w ∈ S, h w^2)/S.card := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hpos]
    nlinarith only [mul_le_mul_of_nonneg_right hcs hpos.le]
  calc
    _ = (a*S.card/D)^2 * ((∑ w ∈ S, h w)/S.card)^2 := by field_simp
    _ ≤ C^2*((∑ w ∈ S, h w^2)/S.card) := mul_le_mul hbound hmean (sq_nonneg _) (sq_nonneg _)
    _ = _ := by ring

/-- Equation (5) on a single measurable bin, for any integrable spatial
majorant. All prefix labels and multiplicities are those of the true kernels. -/
theorem relative_bin_jensen (m b : ℕ) {I : Set ℝ} (hI : I ⊆ Set.Icc 0 1)
    (hmI : MeasurableSet I) {C : ℝ} (hC : 0 ≤ C)
    (hD : ∀ z ∈ I, 0 < triangleKernel m z)
    (hcount : ∀ z ∈ I, kernelScale m * (relativeActive m I).card ≤ C*triangleKernel m z)
    {M : ℝ → ℝ} (hM : Integrable M) (hM₀ : ∀ u, 0 ≤ M u)
    (hbound : ∀ z ∈ I, ∀ u, relativeTail b z u ^2 ≤ M u) :
    (∫ z in I, ((triangleKernel (m+b+1) z-triangleKernel (m+b) z)/triangleKernel m z)^2) ≤
      (C^2/16)*(kernelScale m/4)*∫ u, M u := by
  classical
  let S := relativeActive m I
  let F (w : DifferenceWord m × DifferenceWord m) (z : ℝ) := M (relativeArgument w z)
  have hF (w) : Integrable (F w) := by
    let q := kernelA w.1+kernelB w.2
    have hq : 0 < q := by dsimp [q]; linarith [(kernelA_mem_Icc w.1).1,(kernelB_mem_Icc w.2).1,kernelScale_pos m]
    have he (z : ℝ) : relativeArgument w z = -(q/kernelScale m)*z - -(kernelA w.1/kernelScale m) := by
      dsimp [relativeArgument,q]; ring
    dsimp only [F]; simp_rw [he]
    exact (hM.comp_sub_right _).comp_mul_left' (neg_ne_zero.mpr (div_ne_zero hq.ne' (kernelScale_pos m).ne'))
  have hW : 0 ≤ (C/4)^2/(S.card : ℝ) := by positivity
  let G (z : ℝ) := ((triangleKernel (m+b+1) z-triangleKernel (m+b) z)/triangleKernel m z)^2
  have hR : 0 ≤ (C^2/16)*(kernelScale m/4)*∫ u, M u := by
    have := kernelScale_pos m; have := integral_nonneg (μ := volume) hM₀; positivity
  change (∫ z in I, G z) ≤ _
  by_cases hGi : IntegrableOn G I
  · have hj (z : ℝ) (hz : z ∈ I) : G z ≤ ((C/4)^2/(S.card : ℝ))*(∑ w ∈ S, F w z) := by
      dsimp only [G]
      rw [triangleKernel_diff_eq_active _ _ hI hz]
      have hcard := hcount z hz
      apply (relative_jensen S _ (by have := kernelScale_pos m; positivity) (by positivity)
        (hD z hz) (show kernelScale m/4*(S.card : ℝ) ≤ (C/4)*triangleKernel m z by
          dsimp only [S]; linarith)).trans
      exact mul_le_mul_of_nonneg_left (sum_le_sum (fun w _ => hbound _ hz _)) hW
    have ht := setIntegral_mono_on hGi (((integrable_finsetSum S fun w _ => hF w).const_mul _).integrableOn)
      hmI hj
    rw [integral_const_mul,integral_finsetSum S (fun w _ => (hF w).integrableOn)] at ht
    have hin := sum_le_sum (s := S) (fun w _ => relativeArgument_integral_le w I hM hM₀)
    refine ht.trans ((mul_le_mul_of_nonneg_left hin hW).trans ?_)
    simp only [sum_const,nsmul_eq_mul]
    by_cases hzero : S.card=0
    · simpa [hzero] using hR
    · have hcard₀ : (S.card : ℝ) ≠ 0 := by exact_mod_cast hzero
      apply le_of_eq
      field_simp
      ring
  · simpa [integral_undef hGi] using hR

end Favard
