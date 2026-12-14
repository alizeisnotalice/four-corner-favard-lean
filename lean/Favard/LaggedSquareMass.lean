import Favard.LaggedActive

/-! Linear and quadratic tests on the actual finite labelled delayed paths. -/
noncomputable section
open Finset Set
open scoped Classical
namespace Favard

def laggedJointMass (P : List ℝ) (f : DifferenceDigit → List LaggedPair → ℝ) : ℝ :=
  (1/16)*∑ j, laggedWordMass P (f j)

theorem laggedJointMass_mono (P : List ℝ) {f g : DifferenceDigit → List LaggedPair → ℝ}
    (h : ∀ j ds, ds.length = P.length → f j ds ≤ g j ds) :
    laggedJointMass P f ≤ laggedJointMass P g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => laggedWordMass_mono P (h j)) (by norm_num)

theorem laggedJointMass_mul (P : List ℝ) (a : ℝ) (f : DifferenceDigit → List LaggedPair → ℝ) :
    laggedJointMass P (fun j ds => a*f j ds) = a*laggedJointMass P f := by
  simp only [laggedJointMass,laggedWordMass_mul,← mul_sum]
  ring

theorem laggedJointMass_add (P : List ℝ) (f g : DifferenceDigit → List LaggedPair → ℝ) :
    laggedJointMass P (fun j ds => f j ds+g j ds) = laggedJointMass P f+laggedJointMass P g := by
  simp only [laggedJointMass,laggedWordMass_add,sum_add_distrib,mul_add]

theorem laggedJointMass_sub (P : List ℝ) (f g : DifferenceDigit → List LaggedPair → ℝ) :
    laggedJointMass P (fun j ds => f j ds-g j ds) = laggedJointMass P f-laggedJointMass P g := by
  rw [show (fun j ds => f j ds-g j ds) = fun j ds => f j ds+(-1)*g j ds by
    funext j ds
    ring,laggedJointMass_add,laggedJointMass_mul]
  ring

theorem laggedJointMass_nonneg (P : List ℝ) {f : DifferenceDigit → List LaggedPair → ℝ}
    (h : ∀ j ds, ds.length = P.length → 0 ≤ f j ds) : 0 ≤ laggedJointMass P f := by
  have hz := laggedJointMass_mul P 0 f
  simp only [zero_mul] at hz
  rw [← hz]
  exact laggedJointMass_mono P h

private theorem lagged_quadratic_cs {A B C : ℝ} (hC : 0 ≤ C)
    (h : ∀ r : ℝ, 0 ≤ A-2*r*B+r^2*C) : B^2 ≤ A*C := by
  rcases hC.eq_or_lt with hzero|hpos
  · have hB : B = 0 := by
      by_contra hb
      have hh := h ((A+1)/(2*B))
      have he : A-2*((A+1)/(2*B))*B+((A+1)/(2*B))^2*C = -1 := by
        rw [← hzero,mul_zero,add_zero]
        field_simp [hb] <;> ring
      rw [he] at hh
      linarith only [hh]
    simp [hB,← hzero]
  · have hh := h (B/C)
    have he : A-2*(B/C)*B+(B/C)^2*C = A-B^2/C := by
      field_simp [hpos.ne'] <;> ring
    rw [he] at hh
    exact (div_le_iff₀ hpos).1 (by linarith only [hh])

theorem laggedJointMass_cs (P : List ℝ) (f g : DifferenceDigit → List LaggedPair → ℝ) :
    (laggedJointMass P (fun j ds => f j ds*g j ds))^2 ≤
      laggedJointMass P (fun j ds => f j ds^2)*laggedJointMass P (fun j ds => g j ds^2) := by
  apply lagged_quadratic_cs (laggedJointMass_nonneg P fun _ _ _ => sq_nonneg _)
  intro r
  have hp := laggedJointMass_nonneg P (f := fun j ds => (f j ds-r*g j ds)^2) fun _ _ _ => sq_nonneg _
  have h : (fun j ds => (f j ds-r*g j ds)^2) =
      fun j ds => f j ds^2-(2*r)*(f j ds*g j ds)+r^2*g j ds^2 := by
    funext j ds
    ring
  rw [h,laggedJointMass_add,laggedJointMass_sub,laggedJointMass_mul,laggedJointMass_mul] at hp
  exact hp

def laggedActiveTest (B : Set ℝ) (P : List ℝ) (F : DifferenceDigit → List LaggedPair → ℝ) : ℝ :=
  laggedJointMass P (fun j ds => if laggedWitness B (laggedActiveSeed j) ds then F j ds else 0)

theorem laggedActiveTest_one (B : Set ℝ) (P : List ℝ) :
    laggedActiveTest B P (fun _ _ => 1) = laggedActiveMass B P :=
  rfl

theorem laggedActiveTest_jensen (B : Set ℝ) (P : List ℝ)
    (F : DifferenceDigit → List LaggedPair → ℝ) :
    (laggedActiveTest B P F)^2 ≤ laggedActiveMass B P * laggedActiveTest B P (fun j ds => F j ds^2) := by
  let I : DifferenceDigit → List LaggedPair → ℝ :=
    fun j ds => if laggedWitness B (laggedActiveSeed j) ds then 1 else 0
  let G : DifferenceDigit → List LaggedPair → ℝ :=
    fun j ds => if laggedWitness B (laggedActiveSeed j) ds then F j ds else 0
  have h := laggedJointMass_cs P I G
  have h₁ : (fun j ds => I j ds*G j ds) = G := by
    funext j ds
    by_cases hd : laggedWitness B (laggedActiveSeed j) ds <;> simp [I,G,hd]
  have h₂ : (fun j ds => I j ds^2) = I := by
    funext j ds
    by_cases hd : laggedWitness B (laggedActiveSeed j) ds <;> simp [I,hd]
  have h₃ : (fun j ds => G j ds^2) =
      fun j ds => if laggedWitness B (laggedActiveSeed j) ds then F j ds^2 else 0 := by
    funext j ds
    by_cases hd : laggedWitness B (laggedActiveSeed j) ds <;> simp [G,hd]
  rw [h₁,h₂,h₃] at h
  exact h

end Favard
#print axioms Favard.laggedActiveTest_jensen
