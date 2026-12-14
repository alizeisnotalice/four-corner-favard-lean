import Favard.LaggedPath
import Favard.LaggedTilt

/-! Finite word masses and bins for the delayed chain. -/

noncomputable section
open Finset Set Classical
namespace Favard

abbrev LaggedPair := Fin 3 × Fin 3
abbrev LaggedState := ℝ → ℝ

def laggedPairWeight (h : ℝ) (d : LaggedPair) : ℝ := 4 * laggedTiltProb h d.1 d.2

def laggedPairMass (h : ℝ) (F : LaggedPair → ℝ) : ℝ :=
  ∑ d, laggedPairWeight h d * F d

def laggedWordMass : List ℝ → (List LaggedPair → ℝ) → ℝ
  | [], F => F []
  | h::P, F => laggedPairMass h fun d => laggedWordMass P fun ds => F (d::ds)

theorem laggedPairWeight_nonneg (h : ℝ) (d : LaggedPair) : 0 ≤ laggedPairWeight h d :=
  mul_nonneg (by norm_num) (laggedTiltProb_pos _ _ _).le

theorem laggedPairMass_mono (h : ℝ) : Monotone (laggedPairMass h) :=
  fun _ _ hf => Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hf d) (laggedPairWeight_nonneg h d)

theorem laggedPairMass_add (h : ℝ) (F G : LaggedPair → ℝ) :
    laggedPairMass h (fun d => F d+G d) = laggedPairMass h F+laggedPairMass h G := by
  simp only [laggedPairMass, mul_add, Finset.sum_add_distrib]

theorem laggedPairMass_mul (h a : ℝ) (F : LaggedPair → ℝ) :
    laggedPairMass h (fun d => a*F d) = a*laggedPairMass h F := by
  simp only [laggedPairMass, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by ring

theorem laggedPairMass_const (h a : ℝ) : laggedPairMass h (fun _ => a) = 4*a := by
  unfold laggedPairMass laggedPairWeight
  rw [← Finset.sum_mul]
  simp only [← Finset.mul_sum, Fintype.sum_prod_type, laggedTiltProb_sum, mul_one]

theorem laggedWordMass_mono (P : List ℝ) {F G : List LaggedPair → ℝ}
    (h : ∀ ds : List LaggedPair, ds.length = P.length → F ds ≤ G ds) :
    laggedWordMass P F ≤ laggedWordMass P G := by
  induction P generalizing F G with
  | nil => exact h [] rfl
  | cons k P ih =>
    exact laggedPairMass_mono k fun d => ih fun ds hd => h (d::ds) (by simp [hd])

theorem laggedWordMass_add (P : List ℝ) (F G : List LaggedPair → ℝ) :
    laggedWordMass P (fun ds => F ds+G ds) = laggedWordMass P F+laggedWordMass P G := by
  induction P generalizing F G with
  | nil => rfl
  | cons h P ih =>
    simp only [laggedWordMass, ih, laggedPairMass_add]

theorem laggedWordMass_mul (P : List ℝ) (a : ℝ) (F : List LaggedPair → ℝ) :
    laggedWordMass P (fun ds => a*F ds) = a*laggedWordMass P F := by
  induction P generalizing F with
  | nil => rfl
  | cons h P ih =>
    simp only [laggedWordMass, ih, laggedPairMass_mul]

def laggedExtremePair (positiveState : Bool) : LaggedPair :=
  if positiveState then (0,0) else (2,2)

def laggedExtremeMass (h : ℝ) : ℝ := laggedPairWeight h (2,2)

def laggedExtremeProduct (P : List ℝ) : ℝ := (P.map laggedExtremeMass).prod

theorem laggedExtremeWeight_eq (h : ℝ) (b : Bool) :
    laggedPairWeight h (laggedExtremePair b) = laggedExtremeMass h := by
  cases b
  · rfl
  · exact (laggedExtremeProb_eq h).1.trans (laggedExtremeProb_eq h).2.symm

theorem laggedExtremeProduct_nonneg (P : List ℝ) : 0 ≤ laggedExtremeProduct P := by
  induction P with
  | nil => exact zero_le_one
  | cons h P ih => exact mul_nonneg (laggedPairWeight_nonneg h _) ih

theorem laggedExtremeProduct_append (P Q : List ℝ) :
    laggedExtremeProduct (P++Q) = laggedExtremeProduct P * laggedExtremeProduct Q := by
  simp [laggedExtremeProduct]

theorem laggedWordMass_extreme (P : List ℝ) (b : Bool) :
    laggedWordMass P (fun ds => if ds = List.replicate P.length (laggedExtremePair b) then 1 else 0) =
      laggedExtremeProduct P := by
  induction P with
  | nil => simp [laggedWordMass, laggedExtremeProduct]
  | cons h P ih =>
    simp only [laggedWordMass, List.length_cons, List.replicate_succ, List.cons.injEq]
    have he (d : LaggedPair) :
        laggedWordMass P
          (fun ds => if d = laggedExtremePair b ∧ ds = List.replicate P.length (laggedExtremePair b)
            then 1 else 0) = if d = laggedExtremePair b then laggedExtremeProduct P else 0 := by
      by_cases hd : d = laggedExtremePair b
      · simpa only [hd, true_and, ite_true] using ih
      · rw [ite_eq_right hd]
        simp only [hd, false_and, ite_false]
        have hz := laggedWordMass_mul P 0 (fun _ => 0)
        simpa only [zero_mul] using hz
    simp only [he, laggedPairMass, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, laggedExtremeWeight_eq]
    rfl

/-- One affine transition, viewed as a function of \(z'=U/3\). -/
def laggedShiftFamily (d : LaggedPair) (s : LaggedState) : LaggedState :=
  fun z => 4*s z + transferStep d.1*(3*z) + transferStep d.2*(3-3*z)

def laggedFollow : List LaggedPair → LaggedState → LaggedState
  | [], s => s
  | d::ds, s => laggedFollow ds (laggedShiftFamily d s)

def laggedInnerSeen : List LaggedPair → LaggedState → ℝ → Prop
  | [], s, z => |s z| ≤ 21/25
  | d::ds, s, z => |s z| ≤ 21/25 ∨ laggedInnerSeen ds (laggedShiftFamily d s) z

def laggedWitness (B : Set ℝ) (s : LaggedState) (ds : List LaggedPair) : Prop :=
  ∃ z ∈ B, |laggedFollow ds s z| ≤ 1

def laggedVisited (B : Set ℝ) (s : LaggedState) (ds : List LaggedPair) : Prop :=
  ∃ z ∈ B, |laggedFollow ds s z| ≤ 1 ∧ laggedInnerSeen ds s z

def laggedActiveSeed (j : DifferenceDigit) : LaggedState :=
  fun z => (5+laggedDigit j)*(3*z)-3

/-- Active weighted words. The initial distribution is the fair four-label average,
and the overall factor \(1/4\) matches the mixed terminal test. -/
def laggedActiveMass (B : Set ℝ) (P : List ℝ) : ℝ :=
  (1/16) * ∑ j : DifferenceDigit,
    laggedWordMass P fun ds => if laggedWitness B (laggedActiveSeed j) ds then 1 else 0

theorem laggedWordMass_eval (P : List ℝ) (s : LaggedState) (z : ℝ) (g : ℝ → ℝ) :
    laggedWordMass P (fun ds => g (laggedFollow ds s z)) =
      laggedMixedTransfer (3*z) P g (s z) := by
  induction P generalizing s with
  | nil => rfl
  | cons h P ih =>
    simp only [laggedWordMass, laggedFollow, ih, laggedPairMass, laggedPairWeight,
      Fintype.sum_prod_type, laggedMixedTransfer, laggedTiltedTransfer, laggedShiftFamily]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem laggedMixedTest_le_active (B : Set ℝ) (P : List ℝ) {w : ℝ} (hw : w ∈ B)
    (g : ℝ → ℝ) (C : ℝ)
    (hgo : ∀ x, 1 < |x| → g x ≤ 0) (hgi : ∀ x, g x ≤ C) :
    laggedMixedTest (3*w) P g ≤ C*laggedActiveMass B P := by
  unfold laggedMixedTest laggedDigitAverage laggedActiveMass
  rw [show (1/4:ℝ)*(1/4 * ∑ d : DifferenceDigit,
      laggedMixedTransfer (3*w) P g ((5+laggedDigit d)*(3*w)-3)) =
      (1/16) * ∑ d : DifferenceDigit, laggedMixedTransfer (3*w) P g ((5+laggedDigit d)*(3*w)-3) by ring,
    mul_left_comm C]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← laggedWordMass_mul]
  change laggedMixedTransfer (3*w) P g (laggedActiveSeed j w) ≤ _
  rw [← laggedWordMass_eval]
  apply laggedWordMass_mono
  intro ds _
  by_cases h : laggedWitness B (laggedActiveSeed j) ds
  · simpa only [ite_eq_left h, mul_one] using hgi (laggedFollow ds (laggedActiveSeed j) w)
  · simp only [ite_eq_right h, mul_zero]
    apply hgo
    exact lt_of_not_ge fun ha => h ⟨w, hw, ha⟩

end Favard
