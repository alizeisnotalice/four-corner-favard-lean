import Favard.CubicCoefficientsFourier
import Favard.CubicCoefficientsFreeze
import Favard.CubicInfiniteMass

/-! The two one-step mollifier costs before summing the freezing recurrence. -/

noncomputable section
open Set MeasureTheory Finset
open scoped ENNReal
namespace Favard

/-- The normalized dilation of a real mollifier kernel. -/
def cubicMollifier (φ : ℝ → ℝ) (T x : ℝ) : ℝ := T*φ (T*x)

private theorem abs_cubicMollifier_sub_le {φ : ℝ → ℝ} {L : ℝ}
    (hLip : ∀ x y, |φ x-φ y| ≤ L*|x-y|) {S : ℝ} (hS : 0 ≤ S) (x y : ℝ) :
    |cubicMollifier φ S x-cubicMollifier φ S y| ≤ L*S^2*|x-y| := by
  unfold cubicMollifier
  rw [← mul_sub, abs_mul, abs_of_nonneg hS]
  refine (mul_le_mul_of_nonneg_left (hLip (S*x) (S*y)) hS).trans_eq ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg hS]
  ring

/-- Replacing a frozen trajectory by its linearization costs `17*L*K*T²`
when the trajectory displacement is at most `K*d²`. -/
theorem abs_cubicMollifier_freeze_contrast_le {φ : ℝ → ℝ} {L K d T x y : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, |φ x-φ y| ≤ L*|x-y|) (hd : 0 < d) (hT : 0 < T) (hxy : |x-y| ≤ K*d^2) :
    |(cubicMollifier φ (4*T/d) x-cubicMollifier φ (T/d) x)-
     (cubicMollifier φ (4*T/d) y-cubicMollifier φ (T/d) y)| ≤ 17*L*K*T^2 := by
  rw [show (cubicMollifier φ (4*T/d) x-cubicMollifier φ (T/d) x)-
      (cubicMollifier φ (4*T/d) y-cubicMollifier φ (T/d) y) =
      (cubicMollifier φ (4*T/d) x-cubicMollifier φ (4*T/d) y)-
      (cubicMollifier φ (T/d) x-cubicMollifier φ (T/d) y) by ring]
  calc
    _ ≤ |cubicMollifier φ (4*T/d) x-cubicMollifier φ (4*T/d) y| +
        |cubicMollifier φ (T/d) x-cubicMollifier φ (T/d) y| := abs_sub _ _
    _ ≤ L*(4*T/d)^2*|x-y| + L*(T/d)^2*|x-y| := add_le_add
      (abs_cubicMollifier_sub_le hLip (by positivity) x y)
      (abs_cubicMollifier_sub_le hLip (by positivity) x y)
    _ ≤ L*(4*T/d)^2*(K*d^2) + L*(T/d)^2*(K*d^2) := add_le_add
      (mul_le_mul_of_nonneg_left hxy (by positivity)) (mul_le_mul_of_nonneg_left hxy (by positivity))
    _ = _ := by field_simp [hd.ne']; ring

/-- Boundedness and Lipschitz continuity of the Fourier multiplier yield fractional
cancellation between successive scales, uniformly over the whole line. -/
theorem norm_cubicFourier_contrast_le {F : ℝ → ℂ} {L B T : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hLip : ∀ x y, ‖F x-F y‖ ≤ L*|x-y|) (hbound : ∀ x, ‖F x‖ ≤ B) (hT : 0 < T) (s : ℝ) :
    ‖F (s/(4*T))-F (s/T)‖ ≤ (L+2*B)*(|s|/T)^(1/16:ℝ) := by
  let r := |s|/T
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hdiff : |s/(4*T)-s/T| ≤ r := by
    rw [show s/(4*T)-s/T = -(3/4)*(s/T) by ring, abs_mul, abs_div, abs_of_pos hT]
    norm_num
    exact mul_le_of_le_one_left hr (by norm_num)
  change ‖F (s/(4*T))-F (s/T)‖ ≤ (L+2*B)*r^(1/16:ℝ)
  rcases le_total r 1 with hr₁ | hr₁
  · calc
      _ ≤ L*r := (hLip _ _).trans (mul_le_mul_of_nonneg_left hdiff hL)
      _ ≤ L*r^(1/16:ℝ) :=
        mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one hr hr₁ (by norm_num)) hL
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr _)
  · calc
      _ ≤ 2*B := (norm_sub_le _ _).trans (by linarith only [hbound (s/(4*T)),hbound (s/T)])
      _ ≤ (2*B)*r^(1/16:ℝ) := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hr₁ (by norm_num))
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr _)

private theorem cubicFourier_weighted_contrast_le {F : ℝ → ℂ} {L B T : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hLip : ∀ x y, ‖F x-F y‖ ≤ L*|x-y|) (hbound : ∀ x, ‖F x‖ ≤ B) (hT : 0 < T) (s : ℝ) :
    ‖F (s/(4*T))-F (s/T)‖ ≤ ((L+2*B)*T^(-(1/16):ℝ))*cubicWeight s := by
  refine (norm_cubicFourier_contrast_le hL hB hLip hbound hT s).trans ?_
  have hh : (|s|/T)^(1/16:ℝ) ≤ T^(-(1/16):ℝ)*cubicWeight s := by
    rw [Real.div_rpow (abs_nonneg s) hT.le, Real.rpow_neg hT.le]
    conv_rhs => rw [mul_comm, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hT.le _)
    unfold cubicWeight
    exact Real.rpow_le_rpow (abs_nonneg s) (by linarith) (by norm_num)
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)

/-- The three rescaled infinite transforms on a compact good-angle set have
weighted integral at most four times that set's cubic mass cutoff. -/
theorem cubicGoodSet_triple_coeff {M : ℝ≥0∞} (hM : M < ∞) {z : ℝ} (hz : z ∈ cubicGoodSet M)
    {c₁ c₂ c₃ : ℝ} (hc₁ : 1/2 ≤ |c₁|) (hc₂ : 1/2 ≤ |c₂|) (hc₃ : 1/2 ≤ |c₃|) :
    Integrable (fun s => cubicWeight s * ‖projectionLawFourierZ z (c₁*s) *
      projectionLawFourierZ z (c₂*s) * projectionLawFourierZ z (c₃*s)‖) ∧
    (∫ s, cubicWeight s * ‖projectionLawFourierZ z (c₁*s) *
      projectionLawFourierZ z (c₂*s) * projectionLawFourierZ z (c₃*s)‖) ≤ 4*M.toReal := by
  have hz' : z ∈ Icc (1/4:ℝ) (3/4) := hz.1
  have hd : 0 < 1-z := by linarith [hz'.2]
  have ht : z/(1-z) ≠ -1 := by
    intro h
    have h := (div_eq_iff hd.ne').mp h
    linarith
  have hf : Integrable (cubicInfiniteDensity z) :=
    integrable_cubicInfiniteDensity_of_lt_top ((show cubicInfiniteMass z ≤ M from hz.2).trans_lt hM)
  obtain ⟨hI,hR⟩ := projectionLawFourier_triple_coeff_le ht hf hc₁ hc₂ hc₃
  exact ⟨hI, hR.trans (mul_le_mul_of_nonneg_left
    (integral_cubicInfiniteDensity_le_of_mem_goodSet hM hz) (by norm_num))⟩

/-- A weighted Fourier contrast integrates to `O(T^(-1/16))` against any rescaled
triple of actual projected transforms at a compact good angle. -/
theorem cubicGoodSet_integral_contrast_le {M : ℝ≥0∞} (hM : M < ∞) {z : ℝ} (hz : z ∈ cubicGoodSet M)
    {c₁ c₂ c₃ L B T : ℝ} (hc₁ : 1/2 ≤ |c₁|) (hc₂ : 1/2 ≤ |c₂|) (hc₃ : 1/2 ≤ |c₃|)
    {F : ℝ → ℂ} (hF : Continuous F) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hLip : ∀ x y, ‖F x-F y‖ ≤ L*|x-y|) (hbound : ∀ x, ‖F x‖ ≤ B) (hT : 0 < T) :
    Integrable (fun s => ‖F (s/(4*T))-F (s/T)‖ * ‖projectionLawFourierZ z (c₁*s) *
      projectionLawFourierZ z (c₂*s) * projectionLawFourierZ z (c₃*s)‖) ∧
    (∫ s, ‖F (s/(4*T))-F (s/T)‖ * ‖projectionLawFourierZ z (c₁*s) *
      projectionLawFourierZ z (c₂*s) * projectionLawFourierZ z (c₃*s)‖) ≤
      4*(L+2*B)*M.toReal*T^(-(1/16):ℝ) := by
  let g (s : ℝ) := ‖projectionLawFourierZ z (c₁*s) * projectionLawFourierZ z (c₂*s) * projectionLawFourierZ z (c₃*s)‖
  let f (s : ℝ) := ‖F (s/(4*T))-F (s/T)‖*g s
  let K := (L+2*B)*T^(-(1/16):ℝ)
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨hI,hR⟩ := cubicGoodSet_triple_coeff hM hz hc₁ hc₂ hc₃
  have hdom : Integrable (fun s => K*(cubicWeight s*g s)) := hI.const_mul K
  have hz' : z ∈ Icc (1/4:ℝ) (3/4) := hz.1
  have hd : 0 < 1-z := by linarith [hz'.2]
  have ht : z/(1-z) ≠ -1 := by
    intro h
    have h := (div_eq_iff hd.ne').mp h
    linarith
  have hg : Continuous (projectionLawFourierZ z) := continuous_projectionLawFourier_frequency ht
  have hg' : Continuous g := by
    unfold g
    fun_prop
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hpoint (s : ℝ) : f s ≤ K*(cubicWeight s*g s) := by
    unfold f
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (cubicFourier_weighted_contrast_le hL hB hLip hbound hT s) (norm_nonneg _)
  have hfi : Integrable f := by
    refine hdom.mono' hf.aestronglyMeasurable (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact hpoint s
  refine ⟨hfi, ?_⟩
  change (∫ s, f s) ≤ _
  calc
    _ ≤ ∫ s, K*(cubicWeight s*g s) := integral_mono hfi hdom hpoint
    _ = K*∫ s, cubicWeight s*g s := integral_const_mul _ _
    _ ≤ K*(4*M.toReal) := mul_le_mul_of_nonneg_left hR hK
    _ = _ := by dsimp [K]; ring

/-- A conditional one-step bound turns into the freezing recurrence after weighting
by the active prefix mass and using its bound at the coarser depth. -/
theorem cubicFreeze_step_of_prefix_cost {ι : Type*} [DecidableEq ι] (A Near : Finset ι)
    {w err : ι → ℝ} {B₁ B₀ Bm L K η : ℝ} (j : ℕ)
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hBm : 0 ≤ Bm) (hw : ∀ i ∈ A, 0 ≤ w i)
    (hstep : B₁ ≤ B₀ + ∑ i ∈ A, w i*err i)
    (hzero : ∀ i ∈ A, i ∉ Near → err i ≤ 0)
    (hcost : ∀ i ∈ A ∩ Near, err i ≤ L*cubicFreezeFrequency j^2 +
      K*(cubicFreezeFrequency j)^(-η)/cubicFreezeMesh j)
    (hcap : (∑ i ∈ A ∩ Near, w i) ≤ cubicFreezeMesh j*Bm) :
    B₁ ≤ B₀ + max L K * cubicFreezeError η j * Bm := by
  let d := cubicFreezeMesh j
  let T := cubicFreezeFrequency j
  have hd : 0 < d := by unfold d cubicFreezeMesh; positivity
  have hT : 0 < T := by unfold T cubicFreezeFrequency; positivity
  let c := L*T^2+K*T^(-η)/d
  have hc : 0 ≤ c := by unfold c; positivity
  have hsum : (∑ i ∈ A, w i*err i) ≤ c * ∑ i ∈ A ∩ Near, w i := by
    calc
      _ ≤ ∑ i ∈ A, if i ∈ Near then c*w i else 0 := by
        refine sum_le_sum fun i hi => ?_
        by_cases hin : i ∈ Near
        · rw [ite_eq_left hin, mul_comm c]
          exact mul_le_mul_of_nonneg_left (hcost i (mem_inter.mpr ⟨hi,hin⟩)) (hw i hi)
        · rw [ite_eq_right hin]
          exact mul_nonpos_of_nonneg_of_nonpos (hw i hi) (hzero i hi hin)
      _ = _ := by
        rw [sum_ite, sum_const_zero, add_zero, ← mul_sum]
        congr 1
  have hdiff := hsum.trans (mul_le_mul_of_nonneg_left hcap hc)
  have heq : c*(d*Bm) = (L*(d*T^2)+K*T^(-η))*Bm := by unfold c; field_simp
  have hweighted : L*(d*T^2)+K*T^(-η) ≤ max L K * (d*T^2+T^(-η)) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  exact hstep.trans (add_le_add le_rfl ((hdiff.trans_eq heq).trans (mul_le_mul_of_nonneg_right hweighted hBm)))

end Favard
