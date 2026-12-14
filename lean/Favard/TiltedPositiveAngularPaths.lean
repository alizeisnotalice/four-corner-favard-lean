import Favard.TiltedPositiveAngularSpatial

/-! Weighted balanced words and the geometry of freezing a suffix. -/

noncomputable section
open Set Finset Classical
namespace Favard.TiltedPositiveAngular

open Favard.TiltedPositive Favard.BalancedSchedule

/-- One digit for each law in the ordered prefix. -/
def Words : List ℤ → Type
  | [] => PUnit
  | _ :: P => PairDigit × Words P

instance (P : List ℤ) : Fintype (Words P) := by
  induction P with
  | nil => change Fintype PUnit; infer_instance
  | cons h P ih =>
    letI := ih
    change Fintype (PairDigit × Words P)
    infer_instance

def digits : (P : List ℤ) → Words P → List PairDigit
  | [], _ => []
  | _::P, d => d.1 :: digits P d.2

def wordWeight : (P : List ℤ) → Words P → ℝ
  | [], _ => 1
  | h::P, d => 4 * balancedProb h d.1 * wordWeight P d.2

theorem digits_length (P : List ℤ) (d : Words P) : (digits P d).length = P.length := by
  induction P with
  | nil => rfl
  | cons h P ih => simp only [digits, List.length_cons, ih]

theorem wordWeight_nonneg (P : List ℤ) (d : Words P) : 0 ≤ wordWeight P d := by
  induction P with
  | nil => exact zero_le_one
  | cons h P ih =>
    exact mul_nonneg (mul_nonneg (by norm_num) (balancedProb_nonneg h d.1)) (ih d.2)

def wordSum (P : List ℤ) (f : List PairDigit → ℝ) : ℝ :=
  ∑ d : Words P, wordWeight P d * f (digits P d)

private theorem wordSum_nil (f : List PairDigit → ℝ) : wordSum [] f = f [] := by
  have hcard : Fintype.card (Words []) = 1 := by rfl
  simp [wordSum, digits, wordWeight, hcard]

private theorem wordSum_cons (h : ℤ) (P : List ℤ) (F : List PairDigit → ℝ) :
    wordSum (h::P) F = ∑ d : PairDigit, 4 * balancedProb h d * wordSum P (fun e => F (d::e)) := by
  unfold wordSum
  change (∑ d : PairDigit × Words P, wordWeight (h::P) d * F (digits (h::P) d)) = _
  simp only [Fintype.sum_prod_type, wordWeight, digits, mul_assoc, mul_sum]

theorem wordSum_append (P Q : List ℤ) (f : List PairDigit → ℝ) :
    wordSum (P++Q) f = wordSum P (fun d => wordSum Q (fun e => f (d++e))) := by
  induction P generalizing f with
  | nil => simp only [List.nil_append, wordSum_nil]
  | cons h P ih =>
    simp only [List.cons_append]
    rw [wordSum_cons, wordSum_cons]
    apply sum_congr rfl
    intro d _
    rw [ih]
    rfl

def follow (U : ℝ) : List PairDigit → ℝ → ℝ
  | [], x => x
  | d::ds, x => follow U ds (4*x + pairShift U d)

def state (ds : List PairDigit) (U : ℝ) : ℝ := follow U ds (3-2*U)

theorem follow_append (U : ℝ) (d e : List PairDigit) (x : ℝ) :
    follow U (d++e) x = follow U e (follow U d x) := by
  induction d generalizing x with
  | nil => rfl
  | cons d ds ih => simp only [List.cons_append, follow, ih]

theorem wordSum_follow (U : ℝ) (P : List ℤ) (f : ℝ → ℝ) (x : ℝ) :
    wordSum P (fun d => f (follow U d x)) = run U P f x := by
  induction P generalizing x with
  | nil => simp only [run, wordSum_nil, follow]
  | cons h P ih =>
    simp only [wordSum_cons, follow, ih, Fintype.sum_prod_type, run, tiltTransfer,
      pairShift, tiltShift, balancedProb]

private theorem slope_shift (d : PairDigit) :
    |transferStep d.1-transferStep d.2| ≤ 2 := by
  rcases d with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> norm_num [transferStep]

theorem follow_sub_le (d : List PairDigit) (U V x y : ℝ) :
    |follow U d x - follow V d y| ≤
      (4:ℝ)^d.length * |x-y| + ((4:ℝ)^d.length-1) * |U-V| := by
  induction d generalizing x y with
  | nil => simp [follow]
  | cons d ds ih =>
    have hstep : |(4*x+pairShift U d) - (4*y+pairShift V d)| ≤ 4 * |x-y| + 2 * |U-V| := by
      rw [show (4*x+pairShift U d) - (4*y+pairShift V d) =
        4*(x-y)+(transferStep d.1-transferStep d.2)*(U-V) by unfold pairShift; ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (slope_shift d) (abs_nonneg _))
    simp only [follow, List.length_cons, pow_succ]
    refine (ih _ _).trans ?_
    have hh := mul_le_mul_of_nonneg_left hstep (show 0 ≤ (4:ℝ)^ds.length by positivity)
    have hn : 0 ≤ (4:ℝ)^ds.length * |U-V| := by positivity
    nlinarith only [hh, hn]

theorem follow_param_le (d : List PairDigit) (U V x : ℝ) :
    |follow U d x - follow V d x| ≤ ((4:ℝ)^d.length-1)*|U-V| := by
  simpa using follow_sub_le d U V x x

theorem follow_initial_sub (d : List PairDigit) (U x y : ℝ) :
    follow U d x - follow U d y = (4:ℝ)^d.length * (x-y) := by
  induction d generalizing x y with
  | nil => simp [follow]
  | cons d ds ih =>
    simp only [follow, List.length_cons, pow_succ, ih]
    ring

theorem state_lipschitz (d : List PairDigit) (U V : ℝ) :
    |state d U - state d V| ≤ 3*(4:ℝ)^d.length*|U-V| := by
  unfold state
  have hh := follow_sub_le d U V (3-2*U) (3-2*V)
  rw [show (3-2*U)-(3-2*V) = -(2:ℝ)*(U-V) by ring, abs_mul,
    abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hh
  nlinarith only [hh, abs_nonneg (U-V)]

private theorem follow_affine (d : List PairDigit) (a b : ℝ) :
    ∃ A B : ℝ, ∀ U, follow U d (a*U+b) = A*U+B := by
  induction d generalizing a b with
  | nil => exact ⟨a,b,fun _ => rfl⟩
  | cons d ds ih =>
    obtain ⟨A,B,hAB⟩ := ih (4*a+transferStep d.1-transferStep d.2) (4*b+3*transferStep d.2)
    refine ⟨A,B,fun U => ?_⟩
    rw [follow, show 4*(a*U+b)+pairShift U d =
      (4*a+transferStep d.1-transferStep d.2)*U+(4*b+3*transferStep d.2) by unfold pairShift; ring]
    exact hAB U

theorem state_affine (d : List PairDigit) :
    ∃ a b : ℝ, a ≤ -(4:ℝ)^d.length ∧ ∀ U, state d U = a*U+b := by
  obtain ⟨a,b,h⟩ := follow_affine d (-2) 3
  have hstate (U : ℝ) : state d U = a*U+b := by
    rw [state, show 3-2*U = (-2)*U+3 by ring]
    exact h U
  have ha : state d 1 - state d 0 = a := by rw [hstate 1, hstate 0]; ring
  have h₁ := follow_initial_sub d 1 (3-2*1) 3
  have h₂ := (abs_le.mp (follow_param_le d 1 0 3)).2
  simp only [state, mul_zero, sub_zero] at ha
  norm_num only [sub_zero, abs_one, mul_one] at h₂
  refine ⟨a,b,?_,hstate⟩
  nlinarith only [ha, h₁, h₂]

theorem follow_preserves_exterior {U : ℝ} (hU : U ∈ strip) (d : List PairDigit) {x : ℝ}
    (h : |follow U d x| < 1) : |x| < 1 := by
  induction d generalizing x with
  | nil => exact h
  | cons d ds ih =>
    have h₁ := abs_lt.mp (ih h)
    have h₂ := abs_le.mp (pairShift_abs_le (strip_mem_window hU) d)
    exact abs_lt.mpr ⟨by linarith only [h₁.1,h₂.2], by linarith only [h₁.2,h₂.1]⟩

def active (S : Set ℝ) (d : List PairDigit) : Prop := ∃ U ∈ S, |state d U| < 1

/-- Scaled active mass of the manuscript, with the actual balanced word weights. -/
def activeMass (S : Set ℝ) (P : List ℤ) : ℝ :=
  wordSum P (fun d => if active S d then 1 else 0)

theorem activeMass_nonneg (S : Set ℝ) (P : List ℤ) : 0 ≤ activeMass S P :=
  sum_nonneg fun d _ => mul_nonneg (wordWeight_nonneg P d)
    (by change 0 ≤ if active S (digits P d) then (1 : ℝ) else 0; split <;> norm_num)

def historyDU (P : List ℤ) (U : ℝ) : ℝ := (1/4) * run U P tent (3-2*U)

def historyRU (P : List ℤ) (h : ℤ) (b : ℕ) (U : ℝ) : ℝ :=
  historyDU (P++List.replicate b h) U / historyDU P U

theorem historyDU_nonneg (P : List ℤ) (U : ℝ) : 0 ≤ historyDU P U :=
  mul_nonneg (by norm_num) (run_nonneg _ P (fun x => le_max_right _ _) _)

theorem historyRU_nonneg (P : List ℤ) (h : ℤ) (b : ℕ) (U : ℝ) : 0 ≤ historyRU P h b U :=
  div_nonneg (historyDU_nonneg _ _) (historyDU_nonneg _ _)

theorem historyDU_normShift (P : List ℤ) (t : ℝ) : historyDU P (normShift t) = historyD P t := by
  unfold historyDU historyD
  rw [show 3-2*normShift t = 3-normShift t-normShift t by ring]

theorem historyRU_normShift (P : List ℤ) (h : ℤ) (b : ℕ) (t : ℝ) :
    historyRU P h b (normShift t) = historyR P h b t := by
  simp only [historyRU, historyR, historyDU_normShift]

theorem four_historyDU_le_activeMass (P : List ℤ) {S : Set ℝ} {U : ℝ} (hU : U ∈ S) :
    4*historyDU P U ≤ activeMass S P := by
  unfold historyDU activeMass
  rw [← mul_assoc, show (4:ℝ)*(1/4) = 1 by norm_num, one_mul, ← wordSum_follow]
  apply sum_le_sum
  intro d _
  apply mul_le_mul_of_nonneg_left _ (wordWeight_nonneg P d)
  change tent (state (digits P d) U) ≤ _
  by_cases hd : active S (digits P d)
  · simp only [ite_eq_left hd]
    exact max_le (by linarith only [abs_nonneg (state (digits P d) U)]) zero_le_one
  · simp only [ite_eq_right hd]
    have h := not_lt.mp (fun ht => hd ⟨U,hU,ht⟩)
    exact max_le (sub_nonpos.mpr h) le_rfl

theorem freeze_wide {d e : List PairDigit} {U u v c : ℝ} (hde : e.length ≤ d.length)
    (hc : c ≤ 1/2) (hv : |state (d++e) v| ≤ 1)
    (hmove : |u-v| ≤ c/(4:ℝ)^(d.length+e.length))
    (hfreeze : |u-U| ≤ c/(4:ℝ)^d.length) :
    |follow U e (state d u)| ≤ 3 := by
  have h₁ := state_lipschitz (d++e) u v
  rw [List.length_append] at h₁
  have hmove' : 3*(4:ℝ)^(d.length+e.length)*|u-v| ≤ 3*c := by
    refine (mul_le_mul_of_nonneg_left hmove (by positivity)).trans_eq ?_
    field_simp
  have h₂ := follow_param_le e U u (state d u)
  rw [abs_sub_comm U u] at h₂
  have hpow : (4:ℝ)^e.length ≤ (4:ℝ)^d.length := pow_le_pow_right₀ (by norm_num) hde
  have hx : ((4:ℝ)^e.length-1)*|u-U| ≤ c := by
    have hm := mul_le_mul_of_nonneg_right (show (4:ℝ)^e.length-1 ≤ (4:ℝ)^d.length by linarith)
      (abs_nonneg (u-U))
    refine hm.trans ((mul_le_mul_of_nonneg_left hfreeze (by positivity)).trans_eq ?_)
    field_simp
  have he : follow u e (state d u) = state (d++e) u := by simp only [state, follow_append]
  rw [he] at h₂
  calc
    _ = |(follow U e (state d u)-state (d++e) u)+state (d++e) u| := by
      rw [sub_add_cancel]
    _ ≤ |follow U e (state d u)-state (d++e) u| + |state (d++e) u| := abs_add_le _ _
    _ ≤ c + (3*c+1) := by
      apply add_le_add (h₂.trans hx)
      rw [show state (d++e) u = (state (d++e) u-state (d++e) v)+state (d++e) v by ring]
      exact (abs_add_le _ _).trans (add_le_add (h₁.trans hmove') hv)
    _ ≤ 3 := by linarith only [hc]

end Favard.TiltedPositiveAngular

#print axioms Favard.TiltedPositiveAngular.wordSum_follow
#print axioms Favard.TiltedPositiveAngular.state_affine
#print axioms Favard.TiltedPositiveAngular.freeze_wide
