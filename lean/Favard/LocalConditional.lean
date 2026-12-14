import Favard.LocalCorr
import Favard.ConditionalTail

/-! From absolute conditional mass differences of the actual projected
collisions to the four revealed binary prefixes in the triangle kernel. -/
noncomputable section
open MeasureTheory Finset
open scoped NNReal
namespace Favard

private def transferLabelEquiv :
    DifferenceDigit × DifferenceDigit ≃ Fin 4 × Fin 4 :=
  (Equiv.prodProdProdComm (Fin 2) (Fin 2) (Fin 2) (Fin 2)).trans
    (Equiv.prodCongr finProdFinEquiv finProdFinEquiv)

private theorem transferDigit_bits (z : ℝ) (a b : Fin 2) :
    transferDigit (3*z) (finProdFinEquiv (a,b)) =
      (1-z) * (3 * (a.val : ℝ)) + z * (3 * (b.val : ℝ)) := by
  fin_cases a <;> fin_cases b
  · change (0 : ℝ) = _
    norm_num
  · change 3*z = _
    norm_num
    ring
  · change 3 - 3*z = _
    norm_num
    ring
  · change (3 : ℝ) = _
    norm_num
    ring

private theorem transfer_eq_differenceDigits (z : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    transfer (3*z) f x = ∑ d : DifferenceDigit × DifferenceDigit,
      f (4*x + (1-z) * differenceDigit d.1 + z * differenceDigit d.2) := by
  unfold transfer
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv transferLabelEquiv _ _ ?_
  rintro ⟨⟨a,a'⟩,⟨b,b'⟩⟩
  change f _ = f (4*x + transferDigit (3*z) (finProdFinEquiv (a,b)) -
    transferDigit (3*z) (finProdFinEquiv (a',b')))
  congr 1
  rw [transferDigit_bits, transferDigit_bits]
  simp only [differenceDigit]
  ring

private abbrev JointWord (k : ℕ) := Fin k → DifferenceDigit × DifferenceDigit

private theorem sum_joint_succ {k : ℕ} (f : JointWord (k+1) → ℝ) :
    (∑ w, f w) = ∑ d : DifferenceDigit × DifferenceDigit, ∑ w : JointWord k, f (Fin.cons d w) := by
  rw [← Fintype.sum_prod_type']
  exact ((Fin.consEquiv fun _ => DifferenceDigit × DifferenceDigit).sum_comp f).symm

private theorem joint_prefix_cons_left {k : ℕ} (d : DifferenceDigit × DifferenceDigit)
    (w : JointWord k) :
    differencePrefix (fun j => ((Fin.cons d w : JointWord (k+1)) j).1) =
      (differenceDigit d.1 + differencePrefix (fun j => (w j).1)) / 4 := by
  simp only [differencePrefix, Fin.cons_zero, Fin.tail_def, Fin.cons_succ]

private theorem joint_prefix_cons_right {k : ℕ} (d : DifferenceDigit × DifferenceDigit)
    (w : JointWord k) :
    differencePrefix (fun j => ((Fin.cons d w : JointWord (k+1)) j).2) =
      (differenceDigit d.2 + differencePrefix (fun j => (w j).2)) / 4 := by
  simp only [differencePrefix, Fin.cons_zero, Fin.tail_def, Fin.cons_succ]

private theorem transfer_iterate_eq_joint_sum (k : ℕ) (z x : ℝ) (f : ℝ → ℝ) :
    ((transfer (3*z))^[k] f) x = ∑ w : JointWord k,
      f ((x + (1-z) * differencePrefix (fun j => (w j).1) +
        z * differencePrefix (fun j => (w j).2)) / kernelScale k) := by
  induction k generalizing x with
  | zero => simp [differencePrefix, kernelScale]
  | succ k ih =>
    rw [Function.iterate_succ_apply', transfer_eq_differenceDigits, sum_joint_succ]
    simp_rw [ih, kernelScale_succ, joint_prefix_cons_left, joint_prefix_cons_right]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun w _ => ?_
    congr 1
    field_simp [ne_of_gt (kernelScale_pos k)]
    ring

/-- The ordered difference digit expansion of the unnormalized transfer iterate. -/
theorem transfer_iterate_eq_differencePrefixes_fun (k : ℕ) (z x : ℝ) (f : ℝ → ℝ) :
    ((transfer (3*z))^[k] f) x = ∑ a : DifferenceWord k, ∑ b : DifferenceWord k,
      f ((x + (1-z) * differencePrefix a + z * differencePrefix b) / kernelScale k) := by
  rw [transfer_iterate_eq_joint_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => DifferenceDigit) (fun _ => DifferenceDigit))
    _ _ (fun _ => rfl)

theorem autocorrelation_eq_frozenTail (l : ℕ) (t u : ℝ) :
    autocorrelation l t u = frozenTail l (t/(1+t)) u := by
  let z := t/(1+t)
  have hd : normShift t = 3*z := by simp only [normShift,z,mul_div_assoc]
  rw [autocorrelation_eq_transfer, hd, transfer_iterate_eq_differencePrefixes]
  unfold frozenTail
  have hq : kernelScale l = ((4:ℝ)^l)⁻¹ := by simp [kernelScale]
  have hc : (1/4:ℝ)^l = (kernelScale l)^2 * (4:ℝ)^l := by
    change kernelScale l = _
    rw [hq]
    field_simp
  rw [hc,mul_assoc]
  simp only [scaledTent,hq,div_inv_eq_mul,← Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply congrArg tent
  ring

/-- Conditional variation has the same weights as the normalized transfer
of the absolute residual correlation increment at the middle crossing. -/
theorem conditionalTailVariation_eq_transfer (m l : ℕ) (t : ℝ) :
    conditionalTailVariation m l (t/(1+t)) = (1/4:ℝ)^m *
      ((transfer (normShift t))^[m] (fun u =>
        |autocorrelation (l+1) t u-autocorrelation l t u|))
        (3-normShift t-normShift t) := by
  let z := t/(1+t)
  have hd : normShift t = 3*z := by simp only [normShift,z,mul_div_assoc]
  rw [hd,transfer_iterate_eq_differencePrefixes_fun]
  unfold conditionalTailVariation kernelAverage conditionalTail
  have harg (a b : DifferenceWord m) :
      kernelA a-(kernelA a+kernelB b)*z = 3-3*z-3*z +
        (1-z)*differencePrefix a + z*differencePrefix b := by
    unfold kernelA kernelB
    ring
  have hp := kernelScale_pos m
  simp_rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hp), ← Finset.mul_sum]
  rw [← mul_assoc, sq, mul_assoc (kernelScale m), mul_inv_cancel₀ hp.ne',mul_one]
  change kernelScale m * _ = kernelScale m * _
  congr 1
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [autocorrelation_eq_frozenTail,autocorrelation_eq_frozenTail]
  change |frozenTail (l+1) z ((kernelA a-(kernelA a+kernelB b)*z)/_) - _| = _
  rw [harg]

/-- A single earliest-split class at residual depth m+l. The new and old
energy levels freeze the same m digits and therefore share the same sample. -/
theorem middleCollision_conditioned (m l : ℕ) {t : ℝ} (ht : 0 ≤ t) {K : ℝ≥0}
    {g : ℝ → ℝ} (hL : LipschitzWith K g) (hb : ∀ x, |g x| ≤ 1) :
    |middleCollision ((l+m)+1) t g - middleCollision (l+m) t g| ≤
      ((K:ℝ)/(4:ℝ)^(m+1)) *
        (middleCollision ((l+m)+1) t (fun _ => 1) + middleCollision (l+m) t (fun _ => 1)) +
        (1/2:ℝ)*conditionalTailVariation m l (t/(1+t)) := by
  let c := 3-normShift t-normShift t
  let g' := cornerPull (3-normShift t) g
  have hL' := cornerPull_lipschitz hL (3-normShift t)
  have hb' : ∀ x, |g' x| ≤ 1 := fun x => hb _
  have h₀ := weightedCorr_freeze m l ht c hL' hb'
  have h₁ := weightedCorr_freeze m (l+1) ht c hL' hb'
  rw [show l+1+m = (l+m)+1 by omega] at h₁
  have hsample : |samplePairs m t c g' (autocorrelation (l+1) t) -
      samplePairs m t c g' (autocorrelation l t)| ≤ conditionalTailVariation m l (t/(1+t)) := by
    rw [samplePairs_sub,conditionalTailVariation_eq_transfer]
    exact samplePairs_abs m t c hb' _
  let W₀ := weightedCorr (l+m) t c g'
  let W₁ := weightedCorr ((l+m)+1) t c g'
  let S₀ := samplePairs m t c g' (autocorrelation l t)
  let S₁ := samplePairs m t c g' (autocorrelation (l+1) t)
  have habs : |W₁-W₀| ≤ |W₁-S₁| + |S₁-S₀| + |W₀-S₀| := by
    have he : W₁-W₀ = (W₁-S₁)+(S₁-S₀)-(W₀-S₀) := by ring
    rw [he]
    exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
  change |(1/2:ℝ)*W₁-(1/2:ℝ)*W₀| ≤ _
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have hu (k : ℕ) : middleCollision k t (fun _ => 1) = (1/2:ℝ)*autocorrelation k t c := by
    change _ * weightedCorr k t c (fun _ => 1) = _
    rw [weightedCorr_unit]
  rw [hu,hu,pow_succ, div_mul_eq_div_div]
  simp only [NNReal.coe_div,NNReal.coe_ofNat] at h₀ h₁
  change |W₀-S₀| ≤ _ at h₀
  change |W₁-S₁| ≤ _ at h₁
  change |S₁-S₀| ≤ _ at hsample
  have htotal := habs.trans (add_le_add (add_le_add h₁ hsample) h₀)
  exact (mul_le_mul_of_nonneg_left htotal (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)


end Favard
