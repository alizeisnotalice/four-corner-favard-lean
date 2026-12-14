import Favard.TiltedPositive
import Favard.LaggedTilt
import Favard.BalancedHistoryTransfer

/-! The positive-moment criterion with the exact delayed and balanced digit laws. -/

noncomputable section
open MeasureTheory Set Finset
namespace Favard.TiltedPositive

abbrev PairDigit := Fin 3 × Fin 3

def pairShift (U : ℝ) (d : PairDigit) : ℝ :=
  transferStep d.1*U + transferStep d.2*(3-U)

def laggedProb (h : ℝ) (d : PairDigit) : ℝ := laggedTiltProb h d.1 d.2

def balancedProb (h : ℤ) (d : PairDigit) : ℝ := BalancedSchedule.tiltMass h d.1 d.2

theorem pairShift_abs_le {U : ℝ} (hU : U ∈ Icc (0 : ℝ) 3) (d : PairDigit) :
    |pairShift U d| ≤ 3 := by
  have hdigit (i : Fin 3) : |transferStep i| ≤ 1 := by fin_cases i <;> norm_num [transferStep]
  unfold pairShift
  calc
    _ ≤ |transferStep d.1*U| + |transferStep d.2*(3-U)| := abs_add_le _ _
    _ = |transferStep d.1| * U + |transferStep d.2| * (3-U) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hU.1, abs_of_nonneg (sub_nonneg.mpr hU.2)]
    _ ≤ 1*U + 1*(3-U) := add_le_add
      (mul_le_mul_of_nonneg_right (hdigit d.1) hU.1)
      (mul_le_mul_of_nonneg_right (hdigit d.2) (sub_nonneg.mpr hU.2))
    _ = 3 := by ring

theorem laggedProb_nonneg (h : ℝ) (d : PairDigit) : 0 ≤ laggedProb h d :=
  (laggedTiltProb_pos h d.1 d.2).le

theorem balancedProb_nonneg (h : ℤ) (d : PairDigit) : 0 ≤ balancedProb h d :=
  (BalancedSchedule.tiltMass_pos h d.1 d.2).le

theorem laggedProb_sum (h : ℝ) : ∑ d, laggedProb h d = 1 := by
  simpa only [laggedProb, Fintype.sum_prod_type] using laggedTiltProb_sum h

theorem balancedProb_sum (h : ℤ) : ∑ d, balancedProb h d = 1 := by
  simpa only [balancedProb, Fintype.sum_prod_type] using BalancedSchedule.tiltMass_sum h

theorem op_eq_lagged (h U : ℝ) : op (laggedProb h) (pairShift U) = laggedTiltedTransfer h U := by
  funext f x
  simp only [op, laggedProb, pairShift, laggedTiltedTransfer, Fintype.sum_prod_type, add_assoc]

theorem op_eq_balanced (h : ℤ) (U : ℝ) :
    op (balancedProb h) (pairShift U) = BalancedSchedule.tiltTransfer U h := by
  funext f x
  simp only [op, balancedProb, pairShift, BalancedSchedule.tiltTransfer, BalancedSchedule.tiltShift,
    Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

/-- The spatial moment from a certified row, including each of the three opposing lagged laws. -/
theorem lagged_moment_le (q b : ℕ) (h : ℝ) {U : ℝ} (hU : U ∈ Icc (0 : ℝ) 3)
    {V g : ℝ → ℝ} (hV : Weight V) (hg : Profile g)
    {ℓ G v ρ : ℝ} (hℓ : 0 < ℓ) (hlo : ∀ x ∈ window, ℓ ≤ g x)
    (hG : 0 ≤ G) (hup : ∀ x ∈ window, g x ≤ G) (hv : 0 < v)
    (hVlo : ∀ x ∈ Ioo (-1 : ℝ) 1, v ≤ V x) (hρ : 0 ≤ ρ)
    (hrow : Row q (laggedProb h) (pairShift U) ρ V g) :
    let f := ((laggedTiltedTransfer h U)^[b]) one
    Integrable (fun x => (f x)^(q+1)) ∧
      (∫ x, (f x)^(q+1)) ≤ ((G^q/v) * J q V g one) * ρ^b := by
  simpa only [op_eq_lagged] using
    moment_le q b (laggedProb_nonneg h) (pairShift_abs_le hU) hV hg hℓ hlo hG hup hv hVlo hρ hrow

/-- The spatial moment from a certified row, including each of the three opposing balanced laws. -/
theorem balanced_moment_le (q b : ℕ) (h : ℤ) {U : ℝ} (hU : U ∈ Icc (0 : ℝ) 3)
    {V g : ℝ → ℝ} (hV : Weight V) (hg : Profile g)
    {ℓ G v ρ : ℝ} (hℓ : 0 < ℓ) (hlo : ∀ x ∈ window, ℓ ≤ g x)
    (hG : 0 ≤ G) (hup : ∀ x ∈ window, g x ≤ G) (hv : 0 < v)
    (hVlo : ∀ x ∈ Ioo (-1 : ℝ) 1, v ≤ V x) (hρ : 0 ≤ ρ)
    (hrow : Row q (balancedProb h) (pairShift U) ρ V g) :
    let f := ((BalancedSchedule.tiltTransfer U h)^[b]) one
    Integrable (fun x => (f x)^(q+1)) ∧
      (∫ x, (f x)^(q+1)) ≤ ((G^q/v) * J q V g one) * ρ^b := by
  simpa only [op_eq_balanced] using
    moment_le q b (balancedProb_nonneg h) (pairShift_abs_le hU) hV hg hℓ hlo hG hup hv hVlo hρ hrow

theorem lagged_moment_le_of_upper (q b : ℕ) (h : ℝ) {U : ℝ} (hU : U ∈ Icc (0 : ℝ) 3)
    {g : ℝ → ℝ} (hg : Profile g) {ℓ G K : ℝ} (hℓ : 0 < ℓ)
    (hlo : ∀ x ∈ window, ℓ ≤ g x) (hG : 0 ≤ G) (hup : ∀ x ∈ window, g x ≤ G)
    (hK : 0 ≤ K) (hupper : ∀ x, laggedTiltedTransfer h U g x ≤ K * g x) :
    let f := ((laggedTiltedTransfer h U)^[b]) one
    Integrable (fun x => (f x)^(q+1)) ∧
      (∫ x, (f x)^(q+1)) ≤ (G^q * J q (fun _ => 1) g one) * (K^q)^b := by
  simpa only [op_eq_lagged] using
    moment_le_of_upper q b (laggedProb_nonneg h) (laggedProb_sum h) (pairShift_abs_le hU) hg
      hℓ hlo hG hup hK (by simpa only [op_eq_lagged] using hupper)

theorem balanced_moment_le_of_upper (q b : ℕ) (h : ℤ) {U : ℝ} (hU : U ∈ Icc (0 : ℝ) 3)
    {g : ℝ → ℝ} (hg : Profile g) {ℓ G K : ℝ} (hℓ : 0 < ℓ)
    (hlo : ∀ x ∈ window, ℓ ≤ g x) (hG : 0 ≤ G) (hup : ∀ x ∈ window, g x ≤ G)
    (hK : 0 ≤ K) (hupper : ∀ x, BalancedSchedule.tiltTransfer U h g x ≤ K * g x) :
    let f := ((BalancedSchedule.tiltTransfer U h)^[b]) one
    Integrable (fun x => (f x)^(q+1)) ∧
      (∫ x, (f x)^(q+1)) ≤ (G^q * J q (fun _ => 1) g one) * (K^q)^b := by
  simpa only [op_eq_balanced] using
    moment_le_of_upper q b (balancedProb_nonneg h) (balancedProb_sum h) (pairShift_abs_le hU) hg
      hℓ hlo hG hup hK (by simpa only [op_eq_balanced] using hupper)

/-- An unconditional moment bound for the normalized lagged laws. -/
theorem lagged_moment_le_normalized (q b : ℕ) (h : ℝ) {U : ℝ} (hU : U ∈ Icc (0 : ℝ) 3) :
    let f := ((laggedTiltedTransfer h U)^[b]) one
    Integrable (fun x => (f x)^(q+1)) ∧
      (∫ x, (f x)^(q+1)) ≤ 2 * ((4:ℝ)^q)^b := by
  simpa only [op_eq_lagged] using
    moment_le_normalized q b (laggedProb_nonneg h) (laggedProb_sum h) (pairShift_abs_le hU)

end Favard.TiltedPositive
