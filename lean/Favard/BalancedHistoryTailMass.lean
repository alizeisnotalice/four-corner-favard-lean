import Favard.TiltedPositiveAngularPaths

/-! Weighted mass of the two possible outer tails after a free digit. -/
noncomputable section
open Finset Classical
namespace Favard.TiltedPositiveAngular
open Favard.TiltedPositive Favard.BalancedSchedule

theorem wordSum_mono (P : List ℤ) {f g : List PairDigit → ℝ}
    (h : ∀ d, d.length = P.length → f d ≤ g d) :
    wordSum P f ≤ wordSum P g :=
  sum_le_sum fun d _ =>
    mul_le_mul_of_nonneg_left (h _ (digits_length P d)) (wordWeight_nonneg P d)

theorem wordSum_congr_length (P : List ℤ) {f g : List PairDigit → ℝ}
    (h : ∀ d, d.length = P.length → f d = g d) :
    wordSum P f = wordSum P g :=
  le_antisymm (wordSum_mono P (fun d hd => (h d hd).le)) (wordSum_mono P (fun d hd => (h d hd).ge))

theorem wordSum_nonneg (P : List ℤ) {f : List PairDigit → ℝ}
    (h : ∀ d, d.length = P.length → 0 ≤ f d) :
    0 ≤ wordSum P f :=
  sum_nonneg fun d _ => mul_nonneg (wordWeight_nonneg P d) (h _ (digits_length P d))

theorem wordSum_smul (P : List ℤ) (r : ℝ) (f : List PairDigit → ℝ) :
    wordSum P (fun d => r*f d) = r*wordSum P f := by
  simp only [wordSum,mul_sum]
  apply sum_congr rfl
  intro d _
  ring

theorem wordSum_nil_public (f : List PairDigit → ℝ) : wordSum [] f = f [] := by
  have hcard : Fintype.card (Words []) = 1 := by rfl
  simp [wordSum,digits,wordWeight,hcard]

theorem wordSum_cons_public (h : ℤ) (P : List ℤ) (F : List PairDigit → ℝ) :
    wordSum (h::P) F = ∑ d : PairDigit, 4 * balancedProb h d * wordSum P (fun e => F (d::e)) := by
  unfold wordSum
  change (∑ d : PairDigit × Words P, wordWeight (h::P) d * F (digits (h::P) d)) = _
  simp only [Fintype.sum_prod_type,wordWeight,digits,mul_assoc,mul_sum]

def extremeWeight (h : ℤ) : ℝ := 4*balancedProb h (2,2)

theorem extremeWeight_pos (h : ℤ) : 0 < extremeWeight h :=
  mul_pos (by norm_num) (tiltMass_pos _ _ _)

theorem opposite_extreme_same (h : ℤ) : balancedProb h (0,0) = balancedProb h (2,2) := by
  norm_num [balancedProb,tiltMass,tiltWeight,baseMass,tiltFactor]

theorem wordSum_fixed_digit (P : List ℤ) (a : PairDigit) :
    wordSum P (fun d => if d = List.replicate P.length a then 1 else 0) =
      (P.map (fun h => 4*balancedProb h a)).prod := by
  induction P with
  | nil => simp [wordSum_nil_public]
  | cons h P ih =>
    rw [wordSum_cons_public]
    simp only [List.length_cons,List.replicate_succ,List.map_cons,List.prod_cons]
    have he (e : PairDigit) :
        wordSum P (fun d => if e::d = a::List.replicate P.length a then 1 else 0) =
          if e = a then (P.map fun g => 4*balancedProb g a).prod else 0 := by
      by_cases he : e=a
      · subst e
        simpa only [List.cons.injEq,true_and,ite_true] using ih
      · simp [List.cons.injEq,he,wordSum]
    simp_rw [he,mul_ite,mul_zero]
    simp

def extremalTail (d : List PairDigit) : Prop :=
  d = List.replicate d.length (0,0) ∨ d = List.replicate d.length (2,2)

theorem noFreeTailMass_le (P : List ℤ) :
    wordSum P (fun d => if extremalTail d then 1 else 0) ≤ 2*(P.map extremeWeight).prod := by
  have h := wordSum_congr_length P (f:=fun d => if extremalTail d then 1 else 0)
    (g:=fun d => if d = List.replicate P.length (0,0) ∨
      d = List.replicate P.length (2,2) then 1 else 0) (by
        intro d hd
        simp [extremalTail,hd])
  rw [h]
  apply (wordSum_mono P (g:=fun d =>
    (if d = List.replicate P.length (0,0) then 1 else 0)+
      (if d = List.replicate P.length (2,2) then 1 else 0)) (fun d _ => ?_)).trans
  · simp only [wordSum,mul_add,Finset.sum_add_distrib]
    change
      wordSum P (fun d => if d = List.replicate P.length (0,0) then 1 else 0) +
        wordSum P (fun d => if d = List.replicate P.length (2,2) then 1 else 0) ≤ _
    rw [wordSum_fixed_digit,wordSum_fixed_digit]
    simp only [opposite_extreme_same]
    unfold extremeWeight
    apply le_of_eq
    ring
  · by_cases h₀ : d = List.replicate P.length (0,0) <;>
    by_cases h₁ : d = List.replicate P.length (2,2) <;> simp [h₀,h₁] <;> split <;> norm_num

/-- Up to a constant paying for one free digit, the only outer continuations
are the two fixed extreme strings. -/
theorem oneFreeTailMass_le (P : List ℤ) {amin : ℝ} (ham : 0 < amin)
    (hP : ∀ h ∈ P, amin ≤ extremeWeight h) :
    wordSum P (fun d => if extremalTail (d.drop 1) then 1 else 0) ≤
      (1+8/amin)*(P.map extremeWeight).prod := by
  cases P with
  | nil => simp [wordSum_nil_public,extremalTail,div_nonneg (by norm_num : (0:ℝ) ≤ 8) ham.le]
  | cons h P =>
    rw [wordSum_cons_public]
    simp only [List.drop_succ_cons,List.drop_zero,List.map_cons,List.prod_cons]
    let A := (P.map extremeWeight).prod
    have hAp : 0 ≤ A := by
      apply List.prod_nonneg
      intro x hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      exact (extremeWeight_pos j).le
    have he : (∑ d : PairDigit, 4 * balancedProb h d *
        wordSum P (fun e => if extremalTail e then 1 else 0)) =
        4*wordSum P (fun e => if extremalTail e then 1 else 0) := by
      simp only [←Finset.sum_mul,←Finset.mul_sum,balancedProb_sum,mul_one]
    rw [he]
    calc
      _ ≤ 4*(2*A) := mul_le_mul_of_nonneg_left (noFreeTailMass_le _) (by norm_num : (0:ℝ) ≤ 4)
      _ ≤ (8/amin)*(extremeWeight h*A) := by
        have hx : 8 ≤ (8/amin)*extremeWeight h := by
          calc
            8 = (8/amin)*amin := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left (hP h List.mem_cons_self)
              (div_nonneg (by norm_num) ham.le)
        calc
          4*(2*A) = 8*A := by ring
          _ ≤ ((8/amin)*extremeWeight h)*A := mul_le_mul_of_nonneg_right hx hAp
          _ = _ := by ring
      _ ≤ _ := by
        rw [add_mul,one_mul]
        exact le_add_of_nonneg_left (mul_nonneg (extremeWeight_pos h).le hAp)

end Favard.TiltedPositiveAngular
