import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The exceptional set supplied by the delayed square increments:
a square threshold and a finite angular union. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

theorem lagged_square_bad_bound {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → ℝ} {C w q : ℝ} (hf : Integrable (fun t => f t^2) μ)
    (hL2 : (∫ t, f t^2 ∂μ) ≤ C*Real.exp (2*q)) :
    μ.real {t | Real.exp (w/2+q) < |f t|} ≤ C*Real.exp (-w) := by
  let r := Real.exp (w/2+q)
  have hr : 0 < r := Real.exp_pos _
  have hsub : {t | r < |f t|} ⊆ {t | r^2 ≤ f t^2} := by
    intro t ht
    change r < |f t| at ht
    have hh : r^2 ≤ |f t|^2 := pow_le_pow_left₀ hr.le ht.le 2
    change r^2 ≤ f t^2
    rwa [sq_abs] at hh
  have hm := mul_meas_ge_le_integral_of_nonneg (.of_forall fun t => sq_nonneg (f t)) hf (r^2)
  have hf' : C*Real.exp (-w)*r^2 = C*Real.exp (2*q) := by
    change C*Real.exp (-w)*(Real.exp (w/2+q))^2 = _
    rw [← Real.exp_nsmul, nsmul_eq_mul, mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hr)).mp
  change μ.real {t | r < |f t|} * r^2 ≤ C*Real.exp (-w)*r^2
  rw [hf',mul_comm (μ.real {t | r < |f t|}) (r^2)]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg r)).trans (hm.trans hL2)

/-- One exceptional set works simultaneously for every member of a finite
family of delayed increments. All normalizations are included in `q`. -/
theorem lagged_square_good_family {ι : Type*} [Fintype ι] {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ι → ℝ → ℝ} {q : ι → ℝ} {C w : ℝ}
    (hf : ∀ i, Integrable (fun t => f i t^2) μ)
    (hL2 : ∀ i, (∫ t, f i t^2 ∂μ) ≤ C*Real.exp (2*q i)) :
    ∃ B : Set ℝ, μ.real B ≤ (Fintype.card ι:ℝ)*C*Real.exp (-w) ∧
      ∀ t ∉ B, ∀ i, |f i t| ≤ Real.exp (w/2+q i) := by
  let bad (i : ι) := {t | Real.exp (w/2+q i) < |f i t|}
  refine ⟨⋃ i, bad i, ?_, ?_⟩
  · refine (measureReal_iUnion_fintype_le bad).trans ?_
    calc
      _ ≤ ∑ _i : ι, C*Real.exp (-w) :=
        Finset.sum_le_sum fun i _ => lagged_square_bad_bound (hf i) (hL2 i)
      _ = _ := by simp [nsmul_eq_mul,mul_assoc]
  · intro t ht i
    exact le_of_not_gt fun h => ht (mem_iUnion.mpr ⟨i,h⟩)

end Favard
#print axioms Favard.lagged_square_bad_bound
#print axioms Favard.lagged_square_good_family
