import Favard.LaggedLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The four digit classes in the delayed flat, tilted and independent laws. -/

noncomputable section
open Finset
namespace Favard

def laggedPi (i : Fin 3) : ℝ := if i = 1 then 1/2 else 1/4

def laggedFlatWeight (i j : Fin 3) : ℝ :=
  if i = 1 ∧ j = 1 then 4 else if i = j ∧ i ≠ 1 then 1 else 3

def laggedFlatProb (i j : Fin 3) : ℝ := laggedFlatWeight i j / 24

def laggedIndependentProb (i j : Fin 3) : ℝ := laggedPi i * laggedPi j

def laggedTiltWeight (h : ℝ) (i j : Fin 3) : ℝ :=
  laggedFlatProb i j * (laggedIndependentProb i j / laggedFlatProb i j)^(h/192)

def laggedTiltZ (h : ℝ) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, laggedTiltWeight h i j

def laggedTiltProb (h : ℝ) (i j : Fin 3) : ℝ := laggedTiltWeight h i j / laggedTiltZ h

def laggedTiltedTransfer (h U : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  4 * ∑ i : Fin 3, ∑ j : Fin 3,
    laggedTiltProb h i j * g (4*x+transferStep i*U+transferStep j*(3-U))

theorem laggedFlatProb_pos (i j : Fin 3) : 0 < laggedFlatProb i j := by
  unfold laggedFlatProb laggedFlatWeight
  split_ifs <;> norm_num

theorem laggedIndependentProb_pos (i j : Fin 3) : 0 < laggedIndependentProb i j := by
  unfold laggedIndependentProb laggedPi
  split_ifs <;> norm_num

theorem laggedTiltWeight_pos (h : ℝ) (i j : Fin 3) : 0 < laggedTiltWeight h i j :=
  mul_pos (laggedFlatProb_pos _ _) (Real.rpow_pos_of_pos
    (div_pos (laggedIndependentProb_pos _ _) (laggedFlatProb_pos _ _)) _)

theorem laggedTiltZ_pos (h : ℝ) : 0 < laggedTiltZ h := by
  unfold laggedTiltZ
  exact Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ => laggedTiltWeight_pos h i j)
    Finset.univ_nonempty) Finset.univ_nonempty

theorem laggedTiltProb_pos (h : ℝ) (i j : Fin 3) : 0 < laggedTiltProb h i j :=
  div_pos (laggedTiltWeight_pos _ _ _) (laggedTiltZ_pos _)

theorem laggedTiltProb_sum (h : ℝ) : ∑ i : Fin 3, ∑ j : Fin 3, laggedTiltProb h i j = 1 := by
  simp only [laggedTiltProb, ← Finset.sum_div]
  change laggedTiltZ h / laggedTiltZ h = 1
  exact div_self (laggedTiltZ_pos _).ne'

private theorem laggedFlatProb_sum : ∑ i : Fin 3, ∑ j : Fin 3, laggedFlatProb i j = 1 := by
  norm_num [Fin.sum_univ_succ, laggedFlatProb, laggedFlatWeight]

private theorem laggedIndependentProb_sum : ∑ i : Fin 3, ∑ j : Fin 3, laggedIndependentProb i j = 1 := by
  norm_num [Fin.sum_univ_succ, laggedIndependentProb, laggedPi]

private theorem laggedTiltWeight_zero (i j : Fin 3) : laggedTiltWeight 0 i j = laggedFlatProb i j := by
  simp [laggedTiltWeight]

private theorem laggedTiltWeight_independent (i j : Fin 3) :
    laggedTiltWeight 192 i j = laggedIndependentProb i j := by
  simp only [laggedTiltWeight, div_self (show (192:ℝ) ≠ 0 by norm_num), Real.rpow_one]
  field_simp [(laggedFlatProb_pos i j).ne']

theorem laggedTiltProb_zero (i j : Fin 3) : laggedTiltProb 0 i j = laggedFlatProb i j := by
  unfold laggedTiltProb laggedTiltZ
  simp_rw [laggedTiltWeight_zero]
  rw [laggedFlatProb_sum, div_one]

theorem laggedTiltProb_independent (i j : Fin 3) :
    laggedTiltProb 192 i j = laggedIndependentProb i j := by
  unfold laggedTiltProb laggedTiltZ
  simp_rw [laggedTiltWeight_independent]
  rw [laggedIndependentProb_sum, div_one]

theorem laggedTiltedTransfer_independent (U : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    laggedTiltedTransfer 192 U g x = 4*laggedStep U (3-U) g x := by
  unfold laggedTiltedTransfer laggedStep
  simp_rw [laggedTiltProb_independent, laggedDigitAverage_eq]
  norm_num [Fin.sum_univ_succ,laggedIndependentProb,laggedPi,transferStep]
  ring_nf

/-- Each delayed flat probability differs from the undelayed flat probability
by reflection of the second coordinate of the signed digit pair. -/
def unlaggedTiltWeight (h : ℝ) (i j : Fin 3) : ℝ := laggedTiltWeight h i j.rev

/-- The normalization and the squared-weight sum are both invariant under the
digit reflection exchanging the equal and opposite nonzero classes. -/
theorem laggedTilt_sums_eq_unlagged (h : ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, unlaggedTiltWeight h i j) = laggedTiltZ h ∧
    (∑ i : Fin 3, ∑ j : Fin 3, (unlaggedTiltWeight h i j/laggedTiltZ h)^2) =
      ∑ i : Fin 3, ∑ j : Fin 3, (laggedTiltProb h i j)^2 := by
  constructor
  · unfold unlaggedTiltWeight laggedTiltZ
    exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin 3)) (laggedTiltWeight h i)
  · unfold unlaggedTiltWeight laggedTiltProb
    exact Finset.sum_congr rfl fun i _ =>
      Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin 3)) (fun j => (laggedTiltWeight h i j/laggedTiltZ h)^2)

/-- The likelihood ratios in the four classes are all at least one half. -/
theorem laggedIndependentProb_div_flat_ge (i j : Fin 3) :
    (1/2:ℝ) ≤ laggedIndependentProb i j / laggedFlatProb i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [laggedIndependentProb,laggedFlatProb,laggedPi,laggedFlatWeight]

theorem laggedIndependentProb_div_flat_le (i j : Fin 3) :
    laggedIndependentProb i j / laggedFlatProb i j ≤ (3/2:ℝ) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [laggedIndependentProb,laggedFlatProb,laggedPi,laggedFlatWeight]

theorem laggedTiltZ_eq (h : ℝ) :
    laggedTiltZ h = ((3/2:ℝ)^(h/192) + 2 + (1/2:ℝ)^(h/192))/4 := by
  norm_num [laggedTiltZ,laggedTiltWeight,laggedFlatProb,laggedFlatWeight,
    laggedIndependentProb,laggedPi,Fin.sum_univ_succ]
  ring

theorem laggedTiltZ_le {h : ℝ} (hh : 0 ≤ h) : laggedTiltZ h ≤ (3/2:ℝ)^(h/192) := by
  calc
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, laggedFlatProb i j * (3/2:ℝ)^(h/192) := by
      unfold laggedTiltZ laggedTiltWeight
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (div_nonneg (laggedIndependentProb_pos _ _).le (laggedFlatProb_pos _ _).le)
          (laggedIndependentProb_div_flat_le i j) (by positivity)) (laggedFlatProb_pos _ _).le
    _ = _ := by simp only [← Finset.sum_mul, laggedFlatProb_sum, one_mul]

theorem laggedTiltProb_ge_flat {h : ℝ} (hh : 0 ≤ h) (i j : Fin 3) :
    (1/2:ℝ)^(h/192)/laggedTiltZ h * laggedFlatProb i j ≤ laggedTiltProb h i j := by
  have hpow := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/2)
    (laggedIndependentProb_div_flat_ge i j) (by positivity : 0 ≤ h/192)
  unfold laggedTiltProb laggedTiltWeight
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (by rw [mul_comm ((1/2:ℝ)^(h/192))]; exact mul_le_mul_of_nonneg_left hpow (laggedFlatProb_pos _ _).le)
    (laggedTiltZ_pos h).le

theorem laggedExtremeProb_eq (h : ℝ) :
    4*laggedTiltProb h 0 0 = (1/6)*(3/2:ℝ)^(h/192)/laggedTiltZ h ∧
    4*laggedTiltProb h 2 2 = (1/6)*(3/2:ℝ)^(h/192)/laggedTiltZ h := by
  constructor <;>
    norm_num [laggedTiltProb,laggedTiltWeight,laggedFlatProb,laggedFlatWeight,
      laggedIndependentProb,laggedPi] <;> ring

/-- The free suffix digit can be compared with either extreme weight
uniformly throughout the positive tilt range. -/
theorem laggedExtremeProb_ge {h : ℝ} (hh : 0 ≤ h) :
    (1/6:ℝ) ≤ 4*laggedTiltProb h 0 0 ∧ (1/6:ℝ) ≤ 4*laggedTiltProb h 2 2 := by
  have hc : (1/6:ℝ) ≤ (1/6)*(3/2:ℝ)^(h/192)/laggedTiltZ h :=
    (le_div_iff₀ (laggedTiltZ_pos h)).mpr
      (mul_le_mul_of_nonneg_left (laggedTiltZ_le hh) (by norm_num))
  exact ⟨hc.trans_eq (laggedExtremeProb_eq h).1.symm, hc.trans_eq (laggedExtremeProb_eq h).2.symm⟩

/-- Either extreme transition has scaled mass at most one third for an opposing tilt. -/
theorem laggedExtremeProb_nonpos {h : ℝ} (hh : h ≤ 0) :
    4*laggedTiltProb h 0 0 ≤ (1/3:ℝ) ∧ 4*laggedTiltProb h 2 2 ≤ (1/3:ℝ) := by
  have hA := Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 3/2) (h/192)
  have hB := Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (h/192)
  have hz : (1/2:ℝ) ≤ laggedTiltZ h := by rw [laggedTiltZ_eq]; linarith
  have hC := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1:ℝ) ≤ 3/2)
    (by linarith only [hh] : h/192 ≤ 0)
  have hc : (1/6)*(3/2:ℝ)^(h/192)/laggedTiltZ h ≤ 1/3 :=
    (div_le_iff₀ (laggedTiltZ_pos h)).mpr (by linarith only [hz,hC])
  exact ⟨(laggedExtremeProb_eq h).1.trans_le hc, (laggedExtremeProb_eq h).2.trans_le hc⟩

/-- The contribution of either forced extreme transition is at most half
the flat likelihood penalty for the whole positive tilt range. -/
theorem laggedExtremeProb_le {h : ℝ} (hh : h ≤ 192) :
    4*laggedTiltProb h 2 2 ≤ (1/2)*((1/2:ℝ)^(h/192)/laggedTiltZ h) := by
  rw [(laggedExtremeProb_eq h).2, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (laggedTiltZ_pos _).le
  have h3 : (3:ℝ)^(h/192) ≤ 3 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
      (by linarith : h/192 ≤ 1)).trans_eq (Real.rpow_one _)
  have he : (3/2:ℝ)^(h/192) = (3:ℝ)^(h/192)*(1/2:ℝ)^(h/192) := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (0:ℝ) ≤ 1/2)]
    congr 1
    ring
  rw [he]
  have h := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (h/192))
  linarith only [h]

theorem laggedTiltedTransfer_mono (h U : ℝ) : Monotone (fun g => laggedTiltedTransfer h U g) := by
  intro g f hg x
  unfold laggedTiltedTransfer
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hg _) (laggedTiltProb_pos _ _ _).le) (by norm_num)

theorem laggedTiltedTransfer_const_mul (h U a : ℝ) (g : ℝ → ℝ) :
    (laggedTiltedTransfer h U (fun x => a*g x)) = fun x => a*laggedTiltedTransfer h U g x := by
  funext x
  simp only [laggedTiltedTransfer]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Comparing the delayed tilted law with delayed flat growth. -/
theorem laggedTiltedTransfer_ge_flat {h : ℝ} (hh : 0 ≤ h) (U : ℝ) {g : ℝ → ℝ}
    (hg : ∀ x, 0 ≤ g x) (x : ℝ) :
    ((1/2:ℝ)^(h/192)/laggedTiltZ h) * laggedTiltedTransfer 0 U g x ≤
      laggedTiltedTransfer h U g x := by
  simp only [laggedTiltedTransfer, laggedTiltProb_zero, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have h := mul_le_mul_of_nonneg_right (laggedTiltProb_ge_flat hh i j)
    (hg (4*x + transferStep i*U + transferStep j*(3-U)))
  nlinarith only [h]

/-- Apply a list of tilted laws, in temporal order, to the terminal test. -/
def laggedMixedTransfer (U : ℝ) : List ℝ → (ℝ → ℝ) → (ℝ → ℝ)
  | [], g => g
  | h::hs, g => laggedTiltedTransfer h U (laggedMixedTransfer U hs g)

/-- The initial signed digit is unchanged for any sequence of tilted laws. -/
def laggedMixedTest (U : ℝ) (P : List ℝ) (g : ℝ → ℝ) : ℝ :=
  (1/4) * laggedDigitAverage fun j => laggedMixedTransfer U P g ((5+j)*U-3)

theorem laggedMixedTransfer_mono (U : ℝ) (P : List ℝ) :
    Monotone (laggedMixedTransfer U P) := by
  induction P with
  | nil => exact monotone_id
  | cons h P ih => exact (laggedTiltedTransfer_mono h U).comp ih

theorem laggedMixedTransfer_const_mul (U a : ℝ) (P : List ℝ) (g : ℝ → ℝ) :
    laggedMixedTransfer U P (fun x => a*g x) = fun x => a*laggedMixedTransfer U P g x := by
  induction P with
  | nil => rfl
  | cons h P ih =>
    simp only [laggedMixedTransfer,ih,laggedTiltedTransfer_const_mul]

theorem laggedMixedTransfer_append (U : ℝ) (P Q : List ℝ) (g : ℝ → ℝ) :
    laggedMixedTransfer U (P ++ Q) g = laggedMixedTransfer U P (laggedMixedTransfer U Q g) := by
  induction P with
  | nil => rfl
  | cons h P ih => simp only [List.cons_append,laggedMixedTransfer,ih]

theorem laggedMixedTest_mono (U : ℝ) (P : List ℝ) :
    Monotone (laggedMixedTest U P) := by
  intro f g hfg
  exact mul_le_mul_of_nonneg_left
    (laggedDigitAverage_mono fun _ => laggedMixedTransfer_mono U P hfg _) (by norm_num)

theorem laggedMixedTest_const_mul (U a : ℝ) (P : List ℝ) (g : ℝ → ℝ) :
    laggedMixedTest U P (fun x => a*g x) = a*laggedMixedTest U P g := by
  simp only [laggedMixedTest, laggedMixedTransfer_const_mul, laggedDigitAverage_mul]
  ring

/-- Appending one tilted pair to the genuine mixed test inherits the flat
lower comparison, with the precise uniform likelihood penalty. -/
theorem laggedMixedTest_append_ge {h : ℝ} (hh : 0 ≤ h) (U c : ℝ) (P : List ℝ)
    {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x)
    (hflat : ∀ x, c*g x ≤ laggedTiltedTransfer 0 U g x) :
    (((1/2:ℝ)^(h/192)/laggedTiltZ h)*c) * laggedMixedTest U P g ≤ laggedMixedTest U (P ++ [h]) g := by
  let A : ℝ := (1/2:ℝ)^(h/192)/laggedTiltZ h
  have hA : 0 ≤ A := div_nonneg (Real.rpow_nonneg (by norm_num) _) (laggedTiltZ_pos _).le
  have hp : (fun x => (A*c)*g x) ≤ laggedTiltedTransfer h U g := by
    intro x
    exact (show (A*c)*g x ≤ A*laggedTiltedTransfer 0 U g x by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hflat x) hA).trans
      (laggedTiltedTransfer_ge_flat hh U hg x)
  have hm := laggedMixedTest_mono U P hp
  rw [laggedMixedTest_const_mul] at hm
  simpa only [laggedMixedTest, laggedMixedTransfer_append,laggedMixedTransfer] using hm

theorem laggedMixedTransfer_independent (U : ℝ) (n : ℕ) (g : ℝ → ℝ) :
    laggedMixedTransfer U (List.replicate n 192) g =
      fun x => (4:ℝ)^n*((laggedStep U (3-U))^[n]) g x := by
  induction n with
  | zero => simp [laggedMixedTransfer]
  | succ n ih =>
    rw [List.replicate_succ, laggedMixedTransfer, ih, laggedTiltedTransfer_const_mul]
    funext x
    rw [laggedTiltedTransfer_independent, Function.iterate_succ_apply', pow_succ, mul_assoc]

/-- The mixed sequence of independent laws is exactly the true delayed rate. -/
theorem laggedMixedTest_independent (U : ℝ) (n : ℕ) :
    laggedMixedTest U (List.replicate n 192) tent = laggedRate n U := by
  unfold laggedMixedTest laggedRate laggedAverage
  simp_rw [laggedMixedTransfer_independent, laggedDigitAverage_mul]
  ring

theorem laggedMixedTest_initial_ge {U c : ℝ} (hl : 7/10 ≤ U) (hu : U ≤ 4/5)
    {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) (gc : ∀ x, |x| ≤ 43/50 → c ≤ g x) :
    c/16 ≤ laggedMixedTest U [] g := by
  unfold laggedMixedTest
  rw [laggedDigitAverage_eq]
  simp only [laggedMixedTransfer]
  have hg' : |(5+(-1:ℝ))*U-3| ≤ 43/50 := by
    rw [abs_le]
    constructor <;> linarith
  have h2 : 0 ≤ 2*g ((5+0)*U-3) := mul_nonneg (by norm_num) (hg _)
  have hsum := add_le_add (add_le_add (gc _ hg') h2) (hg ((5+1)*U-3))
  have hout := div_le_div_of_nonneg_right hsum (show 0 ≤ (16:ℝ) by norm_num)
  simp only [add_zero] at hout ⊢
  exact hout.trans_eq (by ring)

end Favard
