import Favard.KernelDigits
import Favard.InteriorPositive

/-! Terminal-state averages and a widened active-prefix estimate for angular bins. -/

noncomputable section
namespace Favard

private def relativeLabelEquiv :
    DifferenceDigit × DifferenceDigit ≃ Fin 4 × Fin 4 :=
  (Equiv.prodProdProdComm (Fin 2) (Fin 2) (Fin 2) (Fin 2)).trans
    (Equiv.prodCongr finProdFinEquiv finProdFinEquiv)

private theorem relativeDigit_bits (z : ℝ) (a b : Fin 2) :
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

private theorem relativeTransfer_eq_differenceDigits (z : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    transfer (3*z) f x = ∑ d : DifferenceDigit × DifferenceDigit,
      f (4*x + (1-z) * differenceDigit d.1 + z * differenceDigit d.2) := by
  unfold transfer
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv relativeLabelEquiv _ _ ?_
  rintro ⟨⟨a,a'⟩,⟨b,b'⟩⟩
  change f _ = f (4*x + transferDigit (3*z) (finProdFinEquiv (a,b)) -
    transferDigit (3*z) (finProdFinEquiv (a',b')))
  congr 1
  rw [relativeDigit_bits, relativeDigit_bits]
  simp only [differenceDigit]
  ring

private abbrev RelativeJointWord (k : ℕ) := Fin k → DifferenceDigit × DifferenceDigit

private theorem relative_sum_joint_succ {k : ℕ} (f : RelativeJointWord (k+1) → ℝ) :
    (∑ w, f w) = ∑ d : DifferenceDigit × DifferenceDigit, ∑ w : RelativeJointWord k, f (Fin.cons d w) := by
  rw [← Fintype.sum_prod_type']
  exact ((Fin.consEquiv fun _ => DifferenceDigit × DifferenceDigit).sum_comp f).symm

private theorem relative_joint_prefix_cons_left {k : ℕ} (d : DifferenceDigit × DifferenceDigit)
    (w : RelativeJointWord k) :
    differencePrefix (fun j => ((Fin.cons d w : RelativeJointWord (k+1)) j).1) =
      (differenceDigit d.1 + differencePrefix (fun j => (w j).1)) / 4 := by
  simp only [differencePrefix, Fin.cons_zero, Fin.tail_def, Fin.cons_succ]

private theorem relative_joint_prefix_cons_right {k : ℕ} (d : DifferenceDigit × DifferenceDigit)
    (w : RelativeJointWord k) :
    differencePrefix (fun j => ((Fin.cons d w : RelativeJointWord (k+1)) j).2) =
      (differenceDigit d.2 + differencePrefix (fun j => (w j).2)) / 4 := by
  simp only [differencePrefix, Fin.cons_zero, Fin.tail_def, Fin.cons_succ]

private theorem relativeTransfer_iterate_eq_joint_sum (k : ℕ) (z x : ℝ) (f : ℝ → ℝ) :
    ((transfer (3*z))^[k] f) x = ∑ w : RelativeJointWord k,
      f ((x + (1-z) * differencePrefix (fun j => (w j).1) +
        z * differencePrefix (fun j => (w j).2)) / kernelScale k) := by
  induction k generalizing x with
  | zero => simp [differencePrefix, kernelScale]
  | succ k ih =>
    rw [Function.iterate_succ_apply', relativeTransfer_eq_differenceDigits, relative_sum_joint_succ]
    simp_rw [ih, kernelScale_succ, relative_joint_prefix_cons_left, relative_joint_prefix_cons_right]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun w _ => ?_
    congr 1
    field_simp [ne_of_gt (kernelScale_pos k)]
    ring

/-- The ordered difference digit expansion of the unnormalized transfer iterate. -/
theorem transfer_iterate_eq_prefix_sum (k : ℕ) (z x : ℝ) (f : ℝ → ℝ) :
    ((transfer (3*z))^[k] f) x = ∑ a : DifferenceWord k, ∑ b : DifferenceWord k,
      f ((x + (1-z) * differencePrefix a + z * differencePrefix b) / kernelScale k) := by
  rw [relativeTransfer_iterate_eq_joint_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => DifferenceDigit) (fun _ => DifferenceDigit))
    _ _ (fun _ => rfl)

/-- The terminal spatial state after a pair of binary difference prefixes. -/
def relativeTerminal {m : ℕ} (z x : ℝ) (v w : DifferenceWord m) : ℝ :=
  (x + (1-z)*differencePrefix v + z*differencePrefix w) / kernelScale m

/-- The normalized transfer profile at a spatial state. -/
def relativeProfile (m : ℕ) (z x : ℝ) : ℝ :=
  kernelScale m * ((transfer (3*z))^[m] tent) x

theorem relativeProfile_eq_sum (m : ℕ) (z x : ℝ) :
    relativeProfile m z x = kernelScale m * ∑ v : DifferenceWord m, ∑ w : DifferenceWord m,
      tent (relativeTerminal z x v w) := by
  rw [relativeProfile, transfer_iterate_eq_prefix_sum]
  rfl

/-- Splitting the transfer into a prefix followed by a tail. -/
theorem relativeProfile_add (m b : ℕ) (z x : ℝ) :
    relativeProfile (m+b) z x = kernelScale m * ∑ v : DifferenceWord m, ∑ w : DifferenceWord m,
      relativeProfile b z (relativeTerminal z x v w) := by
  unfold relativeProfile relativeTerminal
  rw [Function.iterate_add_apply, transfer_iterate_eq_prefix_sum]
  simp only [kernelScale, pow_add, Finset.mul_sum, mul_assoc]

/-- Widening the active interval absorbs motion across a small angular bin. -/
def widenedActive (x : ℝ) : ℝ := if |x| < 5/4 then 1 else 0

private theorem widenedActive_even (x : ℝ) : widenedActive (-x) = widenedActive x := by
  simp only [widenedActive, abs_neg]

private theorem transfer_widened_even (u x : ℝ) : transfer u widenedActive (-x) = transfer u widenedActive x := by
  unfold transfer
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [show 4 * -x + transferDigit u i - transferDigit u j =
    -(4*x + transferDigit u j - transferDigit u i) by ring, widenedActive_even]

private theorem transfer_widened_edge_pos {u x : ℝ} (hl : 1 ≤ u) (hu : u ≤ 3/2)
    (hx : 13/16 ≤ x) : transfer u widenedActive x ≤ widenedActive x := by
  have hz (y : ℝ) (hy : 5/4 ≤ y) : widenedActive y = 0 :=
    ite_eq_right (not_lt_of_ge (hy.trans (le_abs_self y)))
  have hshift : widenedActive (4*x-3) ≤ widenedActive x := by
    unfold widenedActive
    rw [abs_of_nonneg (by linarith : 0 ≤ 4*x-3), abs_of_nonneg (by linarith : 0 ≤ x)]
    split
    · rename_i h
      rw [ite_eq_left (by linarith : x < 5/4)]
    · split <;> norm_num
  rw [transfer_eq_nine, hz (4*x) (by linarith), hz (4*x+u) (by linarith),
    hz (4*x-u) (by linarith), hz (4*x+(3-u)) (by linarith), hz (4*x-(3-u)) (by linarith),
    hz (4*x+3) (by linarith), hz (4*x+u-(3-u)) (by linarith),
    hz (4*x+(3-u)-u) (by linarith)]
  linarith only [hshift]

private theorem transfer_widened_edge {u x : ℝ} (hl : 1 ≤ u) (hu : u ≤ 3/2) (hx : 13/16 ≤ |x|) :
    transfer u widenedActive x ≤ widenedActive x := by
  rcases le_total 0 x with h | h
  · exact transfer_widened_edge_pos hl hu (by simpa only [abs_of_nonneg h] using hx)
  · rw [← transfer_widened_even u x, ← widenedActive_even x]
    exact transfer_widened_edge_pos hl hu (by simpa only [abs_of_nonpos h] using hx)

private theorem transfer_widened_le {u : ℝ} (hl : 1 ≤ u) (hu : u ≤ 3/2) (x : ℝ) :
    transfer u widenedActive x ≤ widenedActive x + 128 * tent x := by
  rcases le_total (13/16 : ℝ) |x| with hx | hx
  · linarith only [transfer_widened_edge hl hu hx, tent_nonneg x]
  · have htent : 3/16 ≤ tent x := (show 3/16 ≤ 1-|x| by linarith).trans (le_max_left _ _)
    have hcap : transfer u widenedActive x ≤ 16 := by
      calc
        _ ≤ transfer u (fun _ => 1) x :=
          transfer_monotone u (fun y => by unfold widenedActive; split <;> norm_num) x
        _ = 16 := by norm_num [transfer_eq_nine]
    have hnonneg : 0 ≤ widenedActive x := by unfold widenedActive; split <;> norm_num
    linarith only [htent, hcap, hnonneg]

private theorem transfer_widened_affine (u r : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    transfer u (fun y => widenedActive y + r * (f y - tent y)) x =
      transfer u widenedActive x + r * (transfer u f x - transfer u tent x) := by
  simp only [transfer, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]

private theorem transfer_iterate_widened_le_aux {u : ℝ} (hl : 1 ≤ u) (hu : u ≤ 3/2)
    (m : ℕ) (x : ℝ) :
    ((transfer u)^[m] widenedActive) x ≤
      widenedActive x + 384 * (((transfer u)^[m] tent) x - tent x) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hbound : (transfer u)^[m] widenedActive ≤
        (fun y => widenedActive y + 384 * (((transfer u)^[m] tent) y - tent y)) := ih
    have h := transfer_monotone u hbound x
    rw [transfer_widened_affine] at h
    simp only [Function.iterate_succ_apply']
    linarith only [h, transfer_widened_le hl hu x, transfer_tent_lower hl hu x]

theorem transfer_iterate_tent_ge_tent {u : ℝ} (hl : 1 ≤ u) (hu : u ≤ 3/2)
    (m : ℕ) (x : ℝ) : tent x ≤ ((transfer u)^[m] tent) x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hbound : tent ≤ (transfer u)^[m] tent := ih
    have h := transfer_monotone u hbound x
    rw [Function.iterate_succ_apply']
    linarith only [h, transfer_tent_lower hl hu x, tent_nonneg x]

/-- A widened active count is uniformly bounded by the tent mass for an interior start. -/
theorem transfer_iterate_widened_le_tent {u ε x : ℝ} (hl : 1 ≤ u) (hu : u ≤ 3/2) (m : ℕ)
    (hε : 0 < ε) (hx : |x| ≤ 1 - ε) :
    ((transfer u)^[m] widenedActive) x ≤ (384 + 1/ε) * ((transfer u)^[m] tent) x := by
  have htent : ε ≤ tent x := (show ε ≤ 1-|x| by linarith).trans (le_max_left _ _)
  have h := mul_le_mul_of_nonneg_left (htent.trans (transfer_iterate_tent_ge_tent hl hu m x))
    (by positivity : 0 ≤ 1/ε)
  rw [div_mul_cancel₀ 1 hε.ne'] at h
  have ha : widenedActive x = 1 := ite_eq_left (by linarith)
  rw [add_mul]
  linarith only [transfer_iterate_widened_le_aux hl hu m x, tent_nonneg x, ha, h]

end Favard
