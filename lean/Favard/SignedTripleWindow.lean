import Favard.SignedTripleMultiplicity
import Mathlib.Algebra.BigOperators.Expect

/-! Uniform spatial window bound using the maximum count, retaining all
the labels even if several starts coincide. -/
noncomputable section
open Set MeasureTheory Finset
open scoped Classical
namespace Favard

def signedStartWindow (k : ℕ) (t q w : ℝ) : Finset ℕ :=
  (Finset.range (4^k)).filter fun i => prefixStart k i t ∈ Icc q (q+w)

theorem signedStartWindow_mass (k : ℕ) {t q w M : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1)
    (hw : 0 ≤ w) (hM : ∀ x, Z k t x ≤ M) :
    ((signedStartWindow k t q w).card : ℝ) / (4:ℝ)^k ≤ (w+1/(4:ℝ)^k)*M := by
  let s := 1/(4:ℝ)^k
  let W := signedStartWindow k t q w
  let S := Icc q (q+w+s)
  let F (i : ℕ) := tile (4^k) i (prefixCoeff k i) t
  have hs : 0 < s := by dsimp [s]; positivity
  have ht : 0 ≤ t := by linarith
  have htile (i : ℕ) : Integrable (F i) :=
    integrable_indicator_iff measurableSet_Icc |>.mpr (integrableOn_const measure_Icc_lt_top.ne)
  have hmass (i : ℕ) (hi : i ∈ W) : (∫ x in S, F i x) = s := by
    obtain ⟨hidx,hmem⟩ := Finset.mem_filter.mp hi
    have he := prefixStart_eq_tileStart k i (Finset.mem_range.mp hidx) ht
    have Hs : (1:ℝ)/((4^k : ℕ) : ℝ) = s := by simp [s]
    let a := tileStart (4^k) i (prefixCoeff k i) t
    have hmem' : a ∈ Icc q (q+w) := by
      change tileStart (4^k) i (prefixCoeff k i) t ∈ _
      rw [← he]
      exact hmem
    have hsub : Icc a (a+s) ⊆ S := by
      rintro x ⟨h₁,h₂⟩
      exact ⟨hmem'.1.trans h₁,by linarith only [h₂,hmem'.2]⟩
    change (∫ x in S, (Icc a (a+1/((4^k:ℕ):ℝ))).indicator (fun _ => (1:ℝ)) x) = s
    rw [Hs,integral_indicator_const _ measurableSet_Icc,Measure.real,
      Measure.restrict_apply measurableSet_Icc,inter_eq_left.mpr hsub]
    change (volume.real (Icc a (a+s))) • (1:ℝ) = s
    rw [Real.volume_real_Icc_of_le (by linarith)]
    simp
  have hZsum := (hasTiles_prefixCoeff k).2.2 t hl hu
  have hsum : ∀ x, (∑ i ∈ W, F i x) ≤ Z k t x := by
    intro x
    rw [hZsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => indicator_nonneg (fun _ _ => zero_le_one) x)
  change (W.card:ℝ)/(4:ℝ)^k ≤ (w+s)*M
  calc
    _ = ∑ i ∈ W, ∫ x in S, F i x := by
      rw [Finset.sum_congr rfl (fun i hi => hmass i hi),Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]
      simp [s]
    _ = ∫ x in S, ∑ i ∈ W, F i x := (integral_finsetSum W (fun i _ => (htile i).integrableOn)).symm
    _ ≤ ∫ _x in S, M := by
      apply setIntegral_mono_on (integrable_finsetSum W (fun i _ => (htile i).integrableOn))
        (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
      exact fun x _ => (hsum x).trans (hM x)
    _ = _ := by
      rw [setIntegral_const,Real.volume_real_Icc_of_le (show q ≤ q+w+s by linarith),smul_eq_mul]
      ring

end Favard
