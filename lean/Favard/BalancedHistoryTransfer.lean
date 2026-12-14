import Favard.ExteriorSummabilityHistory
import Mathlib.Analysis.MeanInequalities

/-! The original and tilted triangle rates on a common digit alphabet. -/
noncomputable section
open Finset
namespace Favard.BalancedSchedule

def baseMass (i j : Fin 3) : ℝ :=
  if i = 1 ∧ j = 1 then 3/20 else
  if i = 1 ∨ j = 1 then 1/8 else
  if i = j then 1/8 else 1/20

def tiltFactor (i j : Fin 3) : ℝ :=
  if i = 1 ∧ j = 1 then 5/3 else
  if i = 1 ∨ j = 1 then 1 else
  if i = j then 1/2 else 5/4

theorem baseMass_pos (i j : Fin 3) : 0 < baseMass i j := by
  unfold baseMass
  split_ifs <;> norm_num

theorem tiltFactor_pos (i j : Fin 3) : 0 < tiltFactor i j := by
  unfold tiltFactor
  split_ifs <;> norm_num

def tiltWeight (h : ℤ) (i j : Fin 3) : ℝ :=
  baseMass i j * (tiltFactor i j)^((h:ℝ)/192)

def tiltZ (h : ℤ) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, tiltWeight h i j

theorem tiltZ_pos (h : ℤ) : 0 < tiltZ h := by
  unfold tiltZ
  exact sum_pos (fun i _ => sum_pos (fun j _ => mul_pos (baseMass_pos i j)
    (Real.rpow_pos_of_pos (tiltFactor_pos i j) _)) univ_nonempty) univ_nonempty

theorem tiltZ_formula (h : ℤ) : tiltZ h =
    (10*(1/2:ℝ)^((h:ℝ)/192)+20+4*(5/4:ℝ)^((h:ℝ)/192)+6*(5/3:ℝ)^((h:ℝ)/192))/40 := by
  norm_num [tiltZ,tiltWeight,baseMass,tiltFactor,Fin.sum_univ_succ]
  ring

def tiltPsi (h : ℤ) : ℝ := Real.log (tiltZ h)

theorem exp_tiltPsi (h : ℤ) : Real.exp (tiltPsi h) = tiltZ h :=
  Real.exp_log (tiltZ_pos h)

def tiltMass (h : ℤ) (i j : Fin 3) : ℝ := tiltWeight h i j / tiltZ h

theorem tiltMass_pos (h : ℤ) (i j : Fin 3) : 0 < tiltMass h i j :=
  div_pos (mul_pos (baseMass_pos i j) (Real.rpow_pos_of_pos (tiltFactor_pos i j) _)) (tiltZ_pos h)

theorem tiltMass_sum (h : ℤ) : (∑ i : Fin 3, ∑ j : Fin 3, tiltMass h i j) = 1 := by
  simp only [tiltMass, ← Finset.sum_div]
  exact div_self (tiltZ_pos h).ne'

theorem tiltMass_zero (i j : Fin 3) : tiltMass 0 i j = baseMass i j := by
  norm_num [tiltMass, tiltWeight, tiltZ_formula]

theorem tiltZ_original : tiltZ 192 = 1 := by
  norm_num [tiltZ_formula]

theorem tiltMass_original (i j : Fin 3) :
    tiltMass 192 i j = ((2-|transferStep i|)*(2-|transferStep j|))/16 := by
  rw [tiltMass, tiltZ_original, div_one]
  fin_cases i <;> fin_cases j <;>
    norm_num [tiltWeight, baseMass, tiltFactor, transferStep]

def tiltShift (u : ℝ) (i j : Fin 3) : ℝ :=
  transferStep i*u+transferStep j*(3-u)

def tiltTransfer (u : ℝ) (h : ℤ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, 4*tiltMass h i j*f (4*x+tiltShift u i j)

theorem tiltTransfer_mono (u : ℝ) (h : ℤ) {f g : ℝ → ℝ} (hfg : f ≤ g) :
    tiltTransfer u h f ≤ tiltTransfer u h g :=
  fun _ => sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hfg _) (by positivity [tiltMass_pos h i j])

theorem tiltTransfer_nonneg (u : ℝ) (h : ℤ) {f : ℝ → ℝ} (hf : 0 ≤ f) :
    0 ≤ tiltTransfer u h f := by
  intro x
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (by positivity [tiltMass_pos h i j]) (hf _)

theorem tiltTransfer_smul (u : ℝ) (h : ℤ) (r : ℝ) (f : ℝ → ℝ) :
    tiltTransfer u h (fun x => r*f x) = fun x => r*tiltTransfer u h f x := by
  funext x
  simp only [tiltTransfer, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem tiltTransfer_original (u : ℝ) (f : ℝ → ℝ) :
    tiltTransfer u 192 f = fun x => (1/4:ℝ)*transfer u f x := by
  funext x
  rw [transfer_eq_weighted]
  simp only [tiltTransfer, tiltShift, tiltMass_original, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [← add_assoc]
  ring

def run (u : ℝ) : List ℤ → (ℝ → ℝ) → ℝ → ℝ
  | [], f => f
  | h::hs, f => tiltTransfer u h (run u hs f)

theorem run_append (u : ℝ) (P Q : List ℤ) (f : ℝ → ℝ) :
    run u (P++Q) f = run u P (run u Q f) := by
  induction P with
  | nil => rfl
  | cons h P ih => simp only [List.cons_append, run, ih]

theorem run_replicate (u : ℝ) (h : ℤ) (n : ℕ) (f : ℝ → ℝ) :
    run u (List.replicate n h) f = (tiltTransfer u h)^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, run, ih, Function.iterate_succ_apply']

theorem run_nonneg (u : ℝ) (P : List ℤ) {f : ℝ → ℝ} (hf : 0 ≤ f) :
    0 ≤ run u P f := by
  induction P with
  | nil => exact hf
  | cons h P ih => exact tiltTransfer_nonneg u h ih

theorem run_mono (u : ℝ) (P : List ℤ) {f g : ℝ → ℝ} (hfg : f ≤ g) :
    run u P f ≤ run u P g := by
  induction P with
  | nil => exact hfg
  | cons h P ih => exact tiltTransfer_mono u h ih

theorem run_smul (u : ℝ) (P : List ℤ) (r : ℝ) (f : ℝ → ℝ) :
    run u P (fun x => r*f x) = fun x => r*run u P f x := by
  induction P with
  | nil => rfl
  | cons h P ih => simp only [run, ih, tiltTransfer_smul]

theorem run_original (u : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    run u (List.replicate n 192) f = fun x => (1/4:ℝ)^n * (transfer u)^[n] f x := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    funext x
    rw [List.replicate_succ,run,ih,tiltTransfer_smul,tiltTransfer_original,
      Function.iterate_succ_apply',pow_succ]
    ring

/-- The paper's quarter of the transfer iterate of the terminal triangle. -/
def historyD (P : List ℤ) (t : ℝ) : ℝ :=
  (1/4) * run (normShift t) P tent (3-normShift t-normShift t)

def historyR (P : List ℤ) (h : ℤ) (k : ℕ) (t : ℝ) : ℝ :=
  historyD (P++List.replicate k h) t / historyD P t

theorem historyD_nonneg (P : List ℤ) (t : ℝ) : 0 ≤ historyD P t :=
  mul_nonneg (by norm_num) (run_nonneg _ P (fun x => le_max_right _ _) _)

theorem historyD_original (n : ℕ) {t : ℝ} (ht : 1/2 ≤ t) (hu : t ≤ 1) :
    historyD (List.replicate n 192) t = energyIncrement n t := by
  rw [historyD,run_original,energyIncrement_eq_transfer n ht hu,pow_succ]
  ring

theorem historyR_original {m n : ℕ} (hmn : m ≤ n) {t : ℝ} (ht : 1/2 ≤ t) (hu : t ≤ 1) :
    historyR (List.replicate m 192) 192 (n-m) t =
      energyIncrement n t / energyIncrement m t := by
  unfold historyR
  rw [← List.replicate_add, Nat.add_sub_of_le hmn, historyD_original n ht hu,
    historyD_original m ht hu]

theorem tiltTransfer_pos_iff (u : ℝ) (h : ℤ) {f : ℝ → ℝ} (hf : 0 ≤ f) (x : ℝ) :
    0 < tiltTransfer u h f x ↔ ∃ i j : Fin 3, 0 < f (4*x+tiltShift u i j) := by
  unfold tiltTransfer
  have hj (i j : Fin 3) : 0 ≤ 4*tiltMass h i j*f (4*x+tiltShift u i j) :=
    mul_nonneg (by positivity [tiltMass_pos h i j]) (hf _)
  have hi (i : Fin 3) : 0 ≤ ∑ j : Fin 3, 4*tiltMass h i j*f (4*x+tiltShift u i j) :=
    sum_nonneg fun j _ => hj i j
  rw [sum_pos_iff_of_nonneg (fun i _ => hi i)]
  simp only [mem_univ,true_and]
  apply exists_congr
  intro i
  rw [sum_pos_iff_of_nonneg (fun j _ => hj i j)]
  simp only [mem_univ,true_and]
  exact exists_congr fun j => mul_pos_iff_of_pos_left (by positivity [tiltMass_pos h i j])

theorem run_pos_iff_of_length_eq (u : ℝ) {P Q : List ℤ} (h : P.length = Q.length)
    {f : ℝ → ℝ} (hf : 0 ≤ f) (x : ℝ) :
    0 < run u P f x ↔ 0 < run u Q f x := by
  induction P generalizing Q x with
  | nil =>
    have he : Q = [] := by simpa using h.symm
    subst Q
    rfl
  | cons i P ih =>
    cases Q with
    | nil => simp at h
    | cons j Q =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp only [run,tiltTransfer_pos_iff _ _ (run_nonneg _ _ hf)]
      simp only [ih h]

theorem historyD_pos (P : List ℤ) {t : ℝ} (ht : 1/2 < t) (hu : t ≤ 1) :
    0 < historyD P t := by
  have hlo : 0 < historyD (List.replicate P.length 192) t := by
    rw [historyD_original P.length ht.le hu]
    exact energyIncrement_pos P.length ht hu
  have hr := (run_pos_iff_of_length_eq (normShift t)
    (P:=P) (Q:=List.replicate P.length 192) (by simp)
    (fun x => le_max_right _ _ : 0 ≤ tent) (3-normShift t-normShift t)).mpr
    ((mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 1/4)).mp hlo)
  exact mul_pos (by norm_num) hr

theorem historyR_pos (P : List ℤ) (h : ℤ) (b : ℕ) {t : ℝ} (ht : 1/2 < t) (hu : t ≤ 1) :
    0 < historyR P h b t :=
  div_pos (historyD_pos _ ht hu) (historyD_pos _ ht hu)

/-- Moving the beginning of a run into its prefix gives an exact multiplicative split. -/
theorem historyR_add (P : List ℤ) (h : ℤ) (k l : ℕ) {t : ℝ} (ht : 1/2 < t) (hu : t ≤ 1) :
    historyR P h (k+l) t = historyR P h k t * historyR (P++List.replicate k h) h l t := by
  unfold historyR
  rw [List.replicate_add,← List.append_assoc]
  field_simp [(historyD_pos (P++List.replicate k h) ht hu).ne']

theorem historyR_reblock (P : List ℤ) (h : ℤ) (k l : ℕ) {t : ℝ} (ht : 1/2 < t) (hu : t ≤ 1) :
    historyR P h (k+l+1) t / historyR P h (k+l) t =
      historyR (P++List.replicate k h) h (l+1) t /
      historyR (P++List.replicate k h) h l t := by
  rw [Nat.add_assoc k l 1,historyR_add P h k (l+1) ht hu,historyR_add P h k l ht hu,
    mul_div_mul_left _ _ (historyR_pos P h k ht hu).ne']

theorem tiltFactor_ge_half (i j : Fin 3) : (1/2:ℝ) ≤ tiltFactor i j := by
  unfold tiltFactor
  split_ifs <;> norm_num

theorem tiltMass_ge_flat {h : ℤ} (hh : 0 ≤ h) (i j : Fin 3) :
    ((1/2:ℝ)^((h:ℝ)/192)/tiltZ h)*baseMass i j ≤ tiltMass h i j := by
  have h_exp : 0 ≤ (h:ℝ)/192 := by positivity
  have hf := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/2) (tiltFactor_ge_half i j) h_exp
  rw [tiltMass, tiltWeight,div_mul_eq_mul_div,mul_comm _ (baseMass i j)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf (baseMass_pos _ _).le) (tiltZ_pos h).le

theorem tilt_extreme_lt_one {h : ℤ} (hh : -192 ≤ h) : 4*tiltMass h 2 2 < 1 := by
  rw [tiltMass,tiltWeight]
  have hZ := tiltZ_pos h
  rw [mul_div_assoc',div_lt_one hZ,tiltZ_formula]
  have he : -1 ≤ (h:ℝ)/192 := by
    have := (show (-192:ℝ) ≤ h by exact_mod_cast hh)
    linarith
  have ha := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (1/2:ℝ) ≤ 1) he
  rw [Real.rpow_neg_one] at ha
  norm_num [baseMass,tiltFactor] at ha ⊢
  have hb : 0 < (5/4:ℝ)^((h:ℝ)/192) := by positivity
  have hc : 0 < (5/3:ℝ)^((h:ℝ)/192) := by positivity
  linarith only [ha,hb,hc]

/-- The actual normalized digit law has the same squared mass as the scalar
formula used in the outward-rounded certificates. -/
theorem tiltMass_squares (h : ℤ) :
    4*(∑ i : Fin 3, ∑ j : Fin 3, (tiltMass h i j)^2) =
      4*(50*((1/2:ℝ)^((h:ℝ)/192))^2+100+8*((5/4:ℝ)^((h:ℝ)/192))^2+
        36*((5/3:ℝ)^((h:ℝ)/192))^2) /
      (10*(1/2:ℝ)^((h:ℝ)/192)+20+4*(5/4:ℝ)^((h:ℝ)/192)+6*(5/3:ℝ)^((h:ℝ)/192))^2 := by
  unfold tiltMass
  simp only [div_pow, ← Finset.sum_div, mul_div_assoc', tiltZ_formula]
  set W := 10*(1/2:ℝ)^((h:ℝ)/192)+20+4*(5/4:ℝ)^((h:ℝ)/192)+6*(5/3:ℝ)^((h:ℝ)/192)
  have hW : 0 < W := by dsimp [W]; positivity
  field_simp [hW.ne']
  norm_num [tiltWeight,baseMass,tiltFactor,Fin.sum_univ_succ]
  ring

def tiltDecay (h : ℤ) : ℝ :=
  -Real.log (4*(∑ i : Fin 3, ∑ j : Fin 3, (tiltMass h i j)^2))/2

end Favard.BalancedSchedule
