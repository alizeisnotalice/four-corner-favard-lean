import Favard.Collision

/-! The transfer identity for the finite-depth energy increments.
The four digit labels remain distinct even if their values coincide. -/

noncomputable section
open MeasureTheory Set Filter
namespace Favard

/-- Overlap of the unit interval with its translate. -/
def tent (c : ℝ) : ℝ := max (1 - |c|) 0

def autocorrelation (n : ℕ) (t c : ℝ) : ℝ := ∫ x, Z n t x * Z n t (x+c)

theorem autocorrelation_zero (t c : ℝ) : autocorrelation 0 t c = tent c := by
  have he : (fun x => Z 0 t x * Z 0 t (x+c)) =
      (Icc (max 0 (-c)) (min 1 (1-c))).indicator (fun _ => (1 : ℝ)) := by
    funext x
    have h : x ∈ Icc (max 0 (-c)) (min 1 (1-c)) ↔
        x ∈ Icc (0 : ℝ) 1 ∧ x+c ∈ Icc (0 : ℝ) 1 := by
      simp only [mem_Icc, max_le_iff, le_min_iff]
      constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;> constructor <;> constructor <;> linarith
    simp only [Z, Set.indicator, h, ite_and, ite_mul, one_mul, zero_mul]
  rw [autocorrelation, he, integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc,
    smul_eq_mul, mul_one, tent]
  rcases le_total 0 c with h | h
  · rw [abs_of_nonneg h, max_eq_left (neg_nonpos.mpr h), min_eq_right (by linarith), sub_zero]
  · rw [abs_of_nonpos h, max_eq_right (neg_nonneg.mpr h), min_eq_left (by linarith)]

/-- The normalized first-digit locations, in the order used in `fourCopies`. -/
def transferDigit (u : ℝ) : Fin 4 → ℝ :=
  Fin.cons 0 (Fin.cons u (Fin.cons (3-u) (fun _ => 3)))

/-- The unnormalized ordered digit-difference operator. -/
def transfer (u : ℝ) (f : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, f (4*c + transferDigit u i - transferDigit u j)

theorem transfer_eq_nine (u : ℝ) (f : ℝ → ℝ) (c : ℝ) :
    transfer u f c = 4 * f (4*c) +
      2 * (f (4*c+u) + f (4*c-u) + f (4*c+(3-u)) + f (4*c-(3-u))) +
      f (4*c+3) + f (4*c-3) + f (4*c+u-(3-u)) + f (4*c+(3-u)-u) := by
  simp [transfer, transferDigit, Fin.sum_univ_succ]
  ring_nf

private theorem Z_succ_digit_sum (n : ℕ) (t x : ℝ) :
    Z (n+1) t x = ∑ i : Fin 4, Z n t (4*x - transferDigit (normShift t) i) := by
  simp [Z_succ, transferDigit, Fin.sum_univ_succ, add_assoc]

private theorem integrable_autocorrelation (n : ℕ) (t c : ℝ) :
    Integrable (fun x => Z n t x * Z n t (x+c)) := by
  simpa only [sub_neg_eq_add] using
    (integrable_Z n t).mul_bdd ((integrable_Z n t).comp_sub_right (-c)).aestronglyMeasurable
      (c := 4 ^ n) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Z_nonneg n t (x - -c))]
        exact Z_le_pow n t (x - -c))

private theorem autocorrelation_pair (n : ℕ) (t c a b : ℝ) :
    (∫ x, Z n t (4*x-a) * Z n t (4*(x+c)-b)) =
      (1/4 : ℝ) * autocorrelation n t (4*c+a-b) := by
  let f := fun y => Z n t y * Z n t (y+(4*c+a-b))
  have he (x : ℝ) : Z n t (4*x-a) * Z n t (4*(x+c)-b) = f (4*x-a) := by
    unfold f
    rw [show 4*x-a+(4*c+a-b) = 4*(x+c)-b by ring]
  simp_rw [he]
  change (∫ x, f (4*x-a)) = (1/4 : ℝ) * ∫ y, f y
  rw [Measure.integral_comp_mul_left (fun y => f (y-a)) 4, integral_sub_right_eq_self]
  norm_num

theorem autocorrelation_succ (n : ℕ) (t c : ℝ) :
    autocorrelation (n+1) t c = (1/4 : ℝ) * transfer (normShift t) (autocorrelation n t) c := by
  have hint (a b : ℝ) :
      Integrable (fun x => Z n t (4*x-a) * Z n t (4*(x+c)-b)) := by
    have h := ((integrable_autocorrelation n t (4*c+a-b)).comp_sub_right a).comp_mul_left'
      (R := 4) (by norm_num)
    simpa only [show ∀ x : ℝ, 4*x-a+(4*c+a-b) = 4*(x+c)-b from fun x => by ring] using h
  rw [autocorrelation, transfer]
  simp_rw [Z_succ_digit_sum, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hint _ _)]
    exact Finset.sum_congr rfl fun j _ => autocorrelation_pair n t c _ _
  · exact fun i _ => integrable_finsetSum _ (fun j _ => hint _ _)

/-- The centered three-point alphabet, indexed by `Fin 3`. -/
def transferStep (i : Fin 3) : ℝ := (i.val : ℝ) - 1

/-- The compact weighted form with parameters `u` and `v = 3 - u`. -/
theorem transfer_eq_weighted (u : ℝ) (f : ℝ → ℝ) (c : ℝ) :
    transfer u f c = ∑ i : Fin 3, ∑ j : Fin 3,
      (2 - |transferStep i|) * (2 - |transferStep j|) *
        f (4*c + transferStep i * u + transferStep j * (3-u)) := by
  rw [transfer_eq_nine]
  norm_num [transferStep, Fin.sum_univ_succ]
  ring_nf

theorem transfer_const_mul (u r : ℝ) (f : ℝ → ℝ) (c : ℝ) :
    transfer u (fun y => r * f y) c = r * transfer u f c := by
  simp only [transfer, Finset.mul_sum]

theorem autocorrelation_eq_transfer (n : ℕ) (t c : ℝ) :
    autocorrelation n t c = (1/4 : ℝ)^n * ((transfer (normShift t))^[n] tent) c := by
  induction n generalizing c with
  | zero => simp [autocorrelation_zero]
  | succ n ih =>
    rw [autocorrelation_succ, funext ih, transfer_const_mul, Function.iterate_succ_apply',
      pow_succ]
    ring

theorem energyIncrement_eq_autocorrelation (n : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    energyIncrement n t = (1/4 : ℝ) * autocorrelation n t (3 - normShift t - normShift t) := by
  have hp : 0 < 1+t := by linarith
  have he (x : ℝ) : 4*((t-1/2)/(1+t))-x = 1-(x+(3-normShift t-normShift t)) := by
    unfold normShift
    field_simp
    ring
  rw [energyIncrement_eq_convolution n hl hu, autocorrelation]
  simp_rw [he, Z_reflect]

/-- The pointwise finite-depth transfer identity in (1) of `angle-transfer.md`. -/
theorem energyIncrement_eq_transfer (n : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    energyIncrement n t = (1/4 : ℝ)^(n+1) *
      ((transfer (normShift t))^[n] tent) (3 - normShift t - normShift t) := by
  rw [energyIncrement_eq_autocorrelation n hl hu, autocorrelation_eq_transfer, pow_succ]
  ring

theorem energy_eq_transfer_sum (n : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    energy n t = 1 + 2 * ∑ k ∈ Finset.range n, (1/4 : ℝ)^(k+1) *
      ((transfer (normShift t))^[k] tent) (3 - normShift t - normShift t) := by
  simp_rw [energy_eq_sum n t, fun k => energyIncrement_eq_transfer k hl hu]

end Favard
