import Favard.LaggedActive

/-! The geometric conditions on a word whose terminal state is active. -/

noncomputable section
open Set
namespace Favard

def laggedFinLabel (i : Fin 3) : DifferenceDigit :=
  if i = 0 then (0,1) else if i = 1 then (0,0) else (1,0)

theorem laggedFinLabel_eq (i : Fin 3) : laggedDigit (laggedFinLabel i) = transferStep i := by
  fin_cases i <;> norm_num [laggedFinLabel, laggedDigit, differenceDigit, transferStep]

private theorem transferStep_neg (i : Fin 3) (h : transferStep i = -1) : i = 0 := by
  fin_cases i <;> norm_num [transferStep] at *

private theorem transferStep_pos (i : Fin 3) (h : transferStep i = 1) : i = 2 := by
  fin_cases i <;> norm_num [transferStep] at *

private theorem transferStep_abs_le (i : Fin 3) : |transferStep i| ≤ 1 := by
  fin_cases i <;> norm_num [transferStep]

private theorem laggedShiftFamily_eq (d : LaggedPair) (s : LaggedState) (z : ℝ) :
    laggedShiftFamily d s z =
      4*s z+(3*z)*laggedDigit (laggedFinLabel d.1)+(3-3*z)*laggedDigit (laggedFinLabel d.2) := by
  rw [laggedShiftFamily,laggedFinLabel_eq,laggedFinLabel_eq]
  ring

theorem laggedFollow_starts_supported {z : ℝ} (hl : 0 ≤ 3*z) (hu : 3*z ≤ 3)
    (ds : List LaggedPair) (s : LaggedState) (h : |laggedFollow ds s z| ≤ 1) : |s z| ≤ 1 := by
  induction ds generalizing s with
  | nil => exact h
  | cons d ds ih =>
    have h' := ih (laggedShiftFamily d s) h
    by_contra hs
    have hex := laggedPath_no_return hl hu (lt_of_not_ge hs) (laggedFinLabel d.1) (laggedFinLabel d.2)
    rw [← laggedShiftFamily_eq] at hex
    exact (not_lt_of_ge h') hex

def laggedHalf (sign : Bool) (x : ℝ) : Prop := if sign then 0 ≤ x else x ≤ 0

private theorem laggedForced {z : ℝ} (hl : 7/10 ≤ 3*z) (hu : 3*z ≤ 4/5)
    (b : Bool) (d : LaggedPair) (s : LaggedState)
    (hs : laggedHalf b (s z)) (hout : ¬ |s z| ≤ 21/25)
    (hnext : |laggedShiftFamily d s z| ≤ 1) :
    d = laggedExtremePair b ∧ laggedHalf b (laggedShiftFamily d s z) := by
  have hh : |4*s z+(3*z)*laggedDigit (laggedFinLabel d.1)+(3-3*z)*laggedDigit (laggedFinLabel d.2)| ≤ 1 :=
    by simpa only [laggedShiftFamily_eq] using hnext
  cases b with
  | false =>
    have hsign : s z ≤ 0 := hs
    rw [abs_of_nonpos hsign] at hout
    obtain ⟨hi,hj,hx⟩ :=
      laggedPath_forced_negative hl hu (by linarith [lt_of_not_ge hout])
        (laggedFinLabel d.1) (laggedFinLabel d.2) hh
    rw [laggedFinLabel_eq] at hi hj
    refine ⟨Prod.ext (transferStep_pos _ hi) (transferStep_pos _ hj), ?_⟩
    rw [← laggedShiftFamily_eq] at hx
    exact hx
  | true =>
    have hsign : 0 ≤ s z := hs
    rw [abs_of_nonneg hsign] at hout
    obtain ⟨hi,hj,hx⟩ :=
      laggedPath_forced_positive hl hu (le_of_lt (lt_of_not_ge hout))
        (laggedFinLabel d.1) (laggedFinLabel d.2) hh
    rw [laggedFinLabel_eq] at hi hj
    refine ⟨Prod.ext (transferStep_neg _ hi) (transferStep_neg _ hj), ?_⟩
    rw [← laggedShiftFamily_eq] at hx
    exact hx

/-- An active suffix with no interior visit consists entirely of one repeated extreme pair. -/
theorem laggedForceList {z : ℝ} (hl : 7/10 ≤ 3*z) (hu : 3*z ≤ 4/5)
    (b : Bool) (ds : List LaggedPair) (s : LaggedState)
    (hs : laggedHalf b (s z)) (hv : ¬ laggedInnerSeen ds s z)
    (hf : |laggedFollow ds s z| ≤ 1) :
    ds = List.replicate ds.length (laggedExtremePair b) := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    have ha : ¬ |s z| ≤ 21/25 ∧ ¬ laggedInnerSeen ds (laggedShiftFamily d s) z := by
      simpa only [laggedInnerSeen, not_or] using hv
    have hb := laggedFollow_starts_supported (by linarith : 0 ≤ 3*z) (by linarith : 3*z ≤ 3)
      ds (laggedShiftFamily d s) hf
    obtain ⟨hd,hs'⟩ := laggedForced hl hu b d s hs ha.1 hb
    rw [List.length_cons, List.replicate_succ, List.cons.injEq]
    exact ⟨hd, ih (laggedShiftFamily d s) hs' ha.2 hf⟩

/-- The affine modulus with the exact slack needed to append a digit. -/
def laggedMotion (n : ℕ) (w : ℝ) (s : LaggedState) : Prop :=
  ∀ z, |s z-s w| ≤ (20*(4:ℝ)^n-2)*|z-w|

theorem laggedMotion_seed (w : ℝ) (j : DifferenceDigit) : laggedMotion 0 w (laggedActiveSeed j) := by
  have hj : |3*(5+laggedDigit j)| ≤ 18 := by
    rw [abs_le]
    obtain ⟨hl,hu⟩ := abs_le.mp (laggedDigit_abs_le j)
    constructor <;> linarith
  intro z
  rw [show laggedActiveSeed j z-laggedActiveSeed j w = (3*(5+laggedDigit j))*(z-w) by
    unfold laggedActiveSeed; ring, abs_mul]
  simpa only [pow_zero, mul_one, show (20:ℝ)-2=18 by norm_num] using
    mul_le_mul_of_nonneg_right hj (abs_nonneg (z-w))

theorem laggedMotion_step {n : ℕ} {w : ℝ} {s : LaggedState} (hs : laggedMotion n w s)
    (d : LaggedPair) : laggedMotion (n+1) w (laggedShiftFamily d s) := by
  intro z
  have hd : |3*(transferStep d.1-transferStep d.2)| ≤ 6 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [(abs_sub (transferStep d.1) (transferStep d.2)),
      transferStep_abs_le d.1, transferStep_abs_le d.2]
  rw [show laggedShiftFamily d s z-laggedShiftFamily d s w =
      4*(s z-s w) + (3*(transferStep d.1-transferStep d.2))*(z-w) by
    unfold laggedShiftFamily; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4), pow_succ]
  have h1 := mul_le_mul_of_nonneg_left (hs z) (by norm_num : (0:ℝ) ≤ 4)
  have h2 := mul_le_mul_of_nonneg_right hd (abs_nonneg (z-w))
  nlinarith only [h1,h2]

theorem laggedMotion_inner {n m : ℕ} (hnm : n ≤ m) {w z : ℝ} {s : LaggedState}
    (hs : laggedMotion n w s) (hclose : |z-w| ≤ 1/((4:ℝ)^m*2048))
    (hi : |s z| ≤ 21/25) : |s w| ≤ 43/50 := by
  have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hnm
  have hm : |s z-s w| ≤ 20/2048 := calc
    _ ≤ (20*(4:ℝ)^n-2)*|z-w| := hs z
    _ ≤ 20*(4:ℝ)^m*|z-w| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      linarith
    _ ≤ 20*(4:ℝ)^m*(1/((4:ℝ)^m*2048)) := mul_le_mul_of_nonneg_left hclose (by positivity)
    _ = _ := by field_simp
  have hA := abs_add_le (s w-s z) (s z)
  rw [sub_add_cancel, abs_sub_comm (s w)] at hA
  linarith only [hm,hi,hA]

theorem laggedVisited_seed_iff (B : Set ℝ) (hB : ∀ z ∈ B,
    3*z ∈ Icc (13821/18432:ℝ) (13827/18432)) (j : DifferenceDigit) (ds : List LaggedPair) :
    laggedVisited B (laggedActiveSeed j) ds ↔ laggedWitness B (laggedActiveSeed j) ds := by
  refine ⟨fun ⟨z,hz,hx,_⟩ => ⟨z,hz,hx⟩, fun ⟨z,hz,hf⟩ => ?_⟩
  have hu := hB z hz
  have hs := laggedFollow_starts_supported (by linarith [hu.1] : 0 ≤ 3*z)
    (by linarith [hu.2] : 3*z ≤ 3) ds (laggedActiveSeed j) hf
  have hgeo := laggedPath_initial_geometry hu j (fun _ => (j,j))
  have hne : laggedDigit j ≠ 1 := fun h => by
    have hx : 1 < laggedActiveSeed j z := hgeo.1 h
    linarith [le_abs_self (laggedActiveSeed j z)]
  have hh : |laggedActiveSeed j z| ≤ 21/25 := hgeo.2 hne
  refine ⟨z,hz,hf,?_⟩
  cases ds with
  | nil => exact hh
  | cons d ds => exact Or.inl hh

end Favard
