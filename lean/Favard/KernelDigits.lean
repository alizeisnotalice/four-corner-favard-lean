import Favard.Transfer

/-! The exact triangle kernel from two independent finite Cantor difference prefixes. -/

noncomputable section
namespace Favard

/-- The spatial scale of a depth-`k` Cantor interval. -/
def kernelScale (k : ℕ) : ℝ := (1/4 : ℝ)^k

theorem kernelScale_pos (k : ℕ) : 0 < kernelScale k := by
  unfold kernelScale
  positivity

theorem kernelScale_succ (k : ℕ) : kernelScale (k+1) = kernelScale k / 4 := by
  rw [kernelScale, kernelScale, pow_succ]
  ring

/-- An ordered pair of binary labels, giving one Cantor difference digit. -/
abbrev DifferenceDigit := Fin 2 × Fin 2

abbrev DifferenceWord (k : ℕ) := Fin k → DifferenceDigit

/-- The signed digit of an ordered pair of Cantor labels. -/
def differenceDigit (d : DifferenceDigit) : ℝ :=
  3 * ((d.1.val : ℝ) - d.2.val)

/-- The signed difference of two finite Cantor prefixes, most significant digit first. -/
def differencePrefix : {k : ℕ} → DifferenceWord k → ℝ
  | 0, _ => 0
  | _k+1, w => (differenceDigit (w 0) + differencePrefix (Fin.tail w)) / 4

theorem differencePrefix_cons {k : ℕ} (d : DifferenceDigit) (w : DifferenceWord k) :
    differencePrefix (Fin.cons d w) = (differenceDigit d + differencePrefix w) / 4 := by
  simp only [differencePrefix, Fin.cons_zero, Fin.tail_cons]

/-- The first translated difference prefix. -/
def kernelA {k : ℕ} (w : DifferenceWord k) : ℝ := 3 + differencePrefix w

/-- The reflected second translated difference prefix. -/
def kernelB {k : ℕ} (w : DifferenceWord k) : ℝ := 3 - differencePrefix w

private theorem differenceDigit_bounds (d : DifferenceDigit) :
    -3 ≤ differenceDigit d ∧ differenceDigit d ≤ 3 := by
  rcases d with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> norm_num [differenceDigit]

theorem differencePrefix_bounds {k : ℕ} (w : DifferenceWord k) :
    -(1-kernelScale k) ≤ differencePrefix w ∧ differencePrefix w ≤ 1-kernelScale k := by
  induction k with
  | zero => norm_num [differencePrefix, kernelScale]
  | succ k ih =>
    have hd := differenceDigit_bounds (w 0)
    have hw := ih (Fin.tail w)
    rw [differencePrefix, kernelScale_succ]
    constructor <;> linarith [hd.1, hd.2, hw.1, hw.2]

theorem kernelA_mem_Icc {k : ℕ} (a : DifferenceWord k) :
    kernelA a ∈ Set.Icc (2 + kernelScale k) (4 - kernelScale k) := by
  have h := differencePrefix_bounds a
  exact ⟨by unfold kernelA; linarith [h.1], by unfold kernelA; linarith [h.2]⟩

theorem kernelB_mem_Icc {k : ℕ} (b : DifferenceWord k) :
    kernelB b ∈ Set.Icc (2 + kernelScale k) (4 - kernelScale k) := by
  have h := differencePrefix_bounds b
  exact ⟨by unfold kernelB; linarith [h.2], by unfold kernelB; linarith [h.1]⟩

/-- The equal-weight average over two independent ordered pairs of binary words. -/
def kernelAverage (k : ℕ) (f : ℝ → ℝ → ℝ) : ℝ :=
  (kernelScale k)^2 * ∑ a : DifferenceWord k, ∑ b : DifferenceWord k, f (kernelA a) (kernelB b)

theorem kernelAverage_one (k : ℕ) : kernelAverage k (fun _ _ => 1) = 1 := by
  have hc : (Fintype.card (DifferenceWord k) : ℝ) = 4^k := by
    norm_num [Fintype.card_fun]
  simp only [kernelAverage, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hc]
  rw [kernelScale, div_pow, one_pow]
  field_simp

/-- The triangle kernel on the whole real line in the parameter `z = t / (1 + t)`. -/
def triangleKernel (k : ℕ) (z : ℝ) : ℝ :=
  (1/(4 * kernelScale k)) * kernelAverage k
    (fun a b => tent ((a - (a+b)*z) / kernelScale k))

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

private theorem transfer_iterate_eq_joint_sum (k : ℕ) (z x : ℝ) :
    ((transfer (3*z))^[k] tent) x = ∑ w : JointWord k,
      tent ((x + (1-z) * differencePrefix (fun j => (w j).1) +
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
theorem transfer_iterate_eq_differencePrefixes (k : ℕ) (z x : ℝ) :
    ((transfer (3*z))^[k] tent) x = ∑ a : DifferenceWord k, ∑ b : DifferenceWord k,
      tent ((x + (1-z) * differencePrefix a + z * differencePrefix b) / kernelScale k) := by
  rw [transfer_iterate_eq_joint_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => DifferenceDigit) (fun _ => DifferenceDigit))
    _ _ (fun _ => rfl)

/-- The triangle kernel agrees with the finite-depth transfer expression at every real `z`. -/
theorem triangleKernel_eq_transfer (k : ℕ) (z : ℝ) :
    triangleKernel k z = (1/4 : ℝ)^(k+1) * ((transfer (3*z))^[k] tent) (3 - 6*z) := by
  have hfactor : 1 / (4 * kernelScale k) * kernelScale k ^ 2 = (1/4 : ℝ)^(k+1) := by
    rw [pow_succ]
    change 1 / (4 * kernelScale k) * kernelScale k ^ 2 = kernelScale k * (1/4)
    field_simp [ne_of_gt (kernelScale_pos k)]
  have harg (a b : DifferenceWord k) :
      kernelA a - (kernelA a + kernelB b)*z =
        3 - 6*z + (1-z)*differencePrefix a + z*differencePrefix b := by
    unfold kernelA kernelB
    ring
  unfold triangleKernel kernelAverage
  simp_rw [harg]
  rw [← transfer_iterate_eq_differencePrefixes, ← mul_assoc, hfactor]

/-- On the slope band the triangle kernel is the normalized energy increment. -/
theorem energyIncrement_eq_triangleKernel (k : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    energyIncrement k t = triangleKernel k (t/(1+t)) := by
  have hn : normShift t = 3 * (t / (1+t)) := by rw [normShift, mul_div_assoc]
  have hc : 3 - normShift t - normShift t = 3 - 6 * (t / (1+t)) := by
    rw [hn]
    ring
  rw [energyIncrement_eq_transfer k hl hu, hc, hn, triangleKernel_eq_transfer]

/-- The exact triangle kernel in the slope parameter. -/
theorem energyIncrement_eq_kernelAverage (k : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    energyIncrement k t = (1/(4 * kernelScale k)) * kernelAverage k
      (fun a b => tent ((a-t*b) / (kernelScale k * (1+t)))) := by
  rw [energyIncrement_eq_triangleKernel k hl hu]
  unfold triangleKernel kernelAverage
  have ht : 1 + t ≠ 0 := by linarith
  simp only [show ∀ a b : ℝ, (a-(a+b)*(t/(1+t)))/kernelScale k =
    (a-t*b)/(kernelScale k * (1+t)) from fun a b => by
      field_simp [ht, ne_of_gt (kernelScale_pos k)]
      ring]

/-- The angular kernels vanish outside the open ratio band. -/
theorem triangleKernel_eq_zero {k : ℕ} {z : ℝ} (hz : z ≤ 1/3 ∨ 2/3 ≤ z) :
    triangleKernel k z = 0 := by
  have hr := kernelScale_pos k
  have hterm (a b : DifferenceWord k) :
      tent ((kernelA a - (kernelA a+kernelB b)*z)/kernelScale k) = 0 := by
    have ha := kernelA_mem_Icc a
    have hb := kernelB_mem_Icc b
    have hab : 0 ≤ kernelA a + kernelB b := by linarith [ha.1, hb.1]
    have harg : 1 ≤ |(kernelA a - (kernelA a+kernelB b)*z)/kernelScale k| := by
      rcases hz with hz | hz
      · refine le_trans ((le_div_iff₀ hr).mpr ?_) (le_abs_self _)
        linarith [ha.1, hb.2, mul_le_mul_of_nonneg_left hz hab]
      · refine le_trans ?_ (neg_le_abs _)
        have h := (div_le_iff₀ hr).mpr (show kernelA a - (kernelA a+kernelB b)*z ≤
            -1 * kernelScale k by linarith [ha.2, hb.1, mul_le_mul_of_nonneg_left hz hab])
        linarith
    exact max_eq_right (by linarith)
  simp [triangleKernel, kernelAverage, hterm]

end Favard
