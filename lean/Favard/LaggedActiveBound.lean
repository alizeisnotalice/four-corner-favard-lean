import Favard.LaggedActiveGeometry

/-! The last-visit sum of the true active word mass. -/

noncomputable section
open Set Finset Classical
namespace Favard

def laggedVisitBound (U : ℝ) (g : ℝ → ℝ) : List ℝ → ℝ → ℝ
  | [], x => g x
  | h::P, x => 8*laggedExtremeProduct P*g x +
    laggedTiltedTransfer h U (laggedVisitBound U g P) x

def laggedInitialMass (U : ℝ) (F : ℝ → ℝ) : ℝ :=
  (1/16) * ∑ j : DifferenceDigit, F ((5+laggedDigit j)*U-3)

theorem laggedInitialMass_mono (U : ℝ) : Monotone (laggedInitialMass U) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => h _) (by norm_num)

theorem laggedInitialMass_add (U : ℝ) (F G : ℝ → ℝ) :
    laggedInitialMass U (fun x => F x + G x) = laggedInitialMass U F + laggedInitialMass U G := by
  simp only [laggedInitialMass, Finset.sum_add_distrib, mul_add]

theorem laggedInitialMass_mul (U a : ℝ) (F : ℝ → ℝ) :
    laggedInitialMass U (fun x => a * F x) = a * laggedInitialMass U F := by
  simp only [laggedInitialMass, ← Finset.mul_sum]
  ring

theorem laggedInitialMass_transfer (U : ℝ) (P : List ℝ) (g : ℝ → ℝ) :
    laggedInitialMass U (laggedMixedTransfer U P g) = laggedMixedTest U P g := by
  unfold laggedInitialMass laggedMixedTest laggedDigitAverage
  ring

theorem laggedPairMass_eval (h z : ℝ) (s : LaggedState) (F : ℝ → ℝ) :
    laggedPairMass h (fun d => F (laggedShiftFamily d s z)) =
      laggedTiltedTransfer h (3*z) F (s z) := by
  simp only [laggedPairMass, laggedPairWeight, Fintype.sum_prod_type, laggedShiftFamily,
    laggedTiltedTransfer, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private def laggedVisitPayoff (B : Set ℝ) (s : LaggedState) (ds : List LaggedPair) : ℝ :=
  if laggedVisited B s ds then 1 else 0

private def laggedExtremePayoff (k : ℕ) (b : Bool) (ds : List LaggedPair) : ℝ :=
  if ds = List.replicate k (laggedExtremePair b) then 1 else 0

private theorem laggedExtremePayoff_nonneg (k : ℕ) (b : Bool) (ds : List LaggedPair) :
    0 ≤ laggedExtremePayoff k b ds := by
  unfold laggedExtremePayoff
  split_ifs <;> norm_num

private theorem laggedVisitPayoff_nonneg (B : Set ℝ) (s : LaggedState) (ds : List LaggedPair) :
    0 ≤ laggedVisitPayoff B s ds := by
  unfold laggedVisitPayoff
  split_ifs <;> norm_num

private theorem laggedVisitPayoff_cons {B : Set ℝ} {w c : ℝ} {g : ℝ → ℝ}
    (hg : ∀ x, 0 ≤ g x) (hc : 0 ≤ c) (hgi : ∀ x, |x| ≤ 43/50 → c ≤ g x)
    (hB : ∀ z ∈ B, 3*z ∈ Icc (13821/18432:ℝ) (13827/18432))
    (n m : ℕ) (hnm : n ≤ m) (hbin : ∀ z ∈ B, |z-w| ≤ 1/((4:ℝ)^m*2048))
    (s : LaggedState) (hmove : laggedMotion n w s) (d : LaggedPair) (ds : List LaggedPair) :
    c * laggedVisitPayoff B s (d::ds) ≤
      g (s w) * (laggedExtremePayoff ds.length false ds + laggedExtremePayoff ds.length true ds) +
        c * laggedVisitPayoff B (laggedShiftFamily d s) ds := by
  have hp : 0 ≤ g (s w)*(laggedExtremePayoff ds.length false ds + laggedExtremePayoff ds.length true ds) :=
    mul_nonneg (hg _) (add_nonneg (laggedExtremePayoff_nonneg _ _ _) (laggedExtremePayoff_nonneg _ _ _))
  have hq : 0 ≤ c*laggedVisitPayoff B (laggedShiftFamily d s) ds :=
    mul_nonneg hc (laggedVisitPayoff_nonneg _ _ _)
  by_cases hv : laggedVisited B s (d::ds)
  · by_cases ht : laggedVisited B (laggedShiftFamily d s) ds
    · simpa only [laggedVisitPayoff, ite_eq_left hv, ite_eq_left ht, mul_one] using le_add_of_nonneg_left (a := c) hp
    · obtain ⟨z,hz,hf,hv'⟩ := hv
      have ht' : ¬laggedInnerSeen ds (laggedShiftFamily d s) z := fun h => ht ⟨z,hz,hf,h⟩
      have hcore : |s z| ≤ 21/25 := (show _ ∨ _ from hv').resolve_right ht'
      have hcen := hgi _ (laggedMotion_inner hnm hmove (hbin z hz) hcore)
      obtain ⟨hl,hu⟩ := hB z hz
      have hl' : 7/10 ≤ 3*z := by linarith only [hl]
      have hu' : 3*z ≤ 4/5 := by linarith only [hu]
      have hrep : 1 ≤ laggedExtremePayoff ds.length false ds + laggedExtremePayoff ds.length true ds := by
        rcases le_total 0 (laggedShiftFamily d s z) with hb | hb
        · have he := laggedForceList hl' hu' true ds (laggedShiftFamily d s) hb ht' hf
          simpa only [laggedExtremePayoff, ite_eq_left he] using
            le_add_of_nonneg_left (a := (1:ℝ)) (laggedExtremePayoff_nonneg ds.length false ds)
        · have he := laggedForceList hl' hu' false ds (laggedShiftFamily d s) hb ht' hf
          simpa only [laggedExtremePayoff, ite_eq_left he] using
            le_add_of_nonneg_right (a := (1:ℝ)) (laggedExtremePayoff_nonneg ds.length true ds)
      have hp' := mul_le_mul_of_nonneg_left hrep (hg (s w))
      simpa only [laggedVisitPayoff, ite_eq_left (show laggedVisited B s (d::ds) from ⟨z,hz,hf,hv'⟩),
        ite_eq_right ht, mul_one, mul_zero, add_zero] using hcen.trans (by simpa only [mul_one] using hp')
  · simpa only [laggedVisitPayoff, ite_eq_right hv, mul_zero] using add_nonneg hp hq

private theorem laggedVisited_le_visitBound {B : Set ℝ} {w c : ℝ} {g : ℝ → ℝ} {m : ℕ}
    (hg : ∀ x, 0 ≤ g x) (hc : 0 ≤ c) (hgi : ∀ x, |x| ≤ 43/50 → c ≤ g x)
    (hB : ∀ z ∈ B, 3*z ∈ Icc (13821/18432:ℝ) (13827/18432))
    (hbin : ∀ z ∈ B, |z-w| ≤ 1/((4:ℝ)^m*2048)) (P : List ℝ) (n : ℕ)
    (hn : n+P.length ≤ m) (s : LaggedState) (hmove : laggedMotion n w s) :
    c * laggedWordMass P (laggedVisitPayoff B s) ≤ laggedVisitBound (3*w) g P (s w) := by
  induction P generalizing n s with
  | nil =>
    change c*(if laggedVisited B s [] then 1 else 0) ≤ g (s w)
    by_cases h : laggedVisited B s []
    · rw [ite_eq_left h, mul_one]
      obtain ⟨z,hz,_,hz'⟩ := h
      exact hgi _ (laggedMotion_inner (by simpa only [List.length_nil,add_zero] using hn)
        hmove (hbin z hz) hz')
    · simpa only [ite_eq_right h,mul_zero] using hg (s w)
  | cons h P ih =>
    have hn' : n+1+P.length ≤ m := by simp only [List.length_cons] at hn; omega
    have hnm : n ≤ m := by omega
    have hb (d : LaggedPair) :
        c * laggedWordMass P (fun ds => laggedVisitPayoff B s (d::ds)) ≤
          2*laggedExtremeProduct P*g (s w) + laggedVisitBound (3*w) g P (laggedShiftFamily d s w) := by
      have he := laggedWordMass_mono P (F := fun ds => c*laggedVisitPayoff B s (d::ds))
        (G := fun ds => g (s w)*(laggedExtremePayoff P.length false ds + laggedExtremePayoff P.length true ds) +
          c*laggedVisitPayoff B (laggedShiftFamily d s) ds)
        (fun ds hd => by simpa only [hd] using laggedVisitPayoff_cons hg hc hgi hB n m hnm hbin s hmove d ds)
      simp only [laggedWordMass_add, laggedWordMass_mul, laggedExtremePayoff, laggedWordMass_extreme] at he
      refine he.trans ?_
      have hi := ih (n+1) hn' (laggedShiftFamily d s) (laggedMotion_step hmove d)
      linarith only [hi]
    calc
      _ = laggedPairMass h (fun d => c*laggedWordMass P (fun ds => laggedVisitPayoff B s (d::ds))) := by
        rw [laggedWordMass, laggedPairMass_mul]
      _ ≤ laggedPairMass h (fun d => 2*laggedExtremeProduct P*g (s w) +
          laggedVisitBound (3*w) g P (laggedShiftFamily d s w)) := laggedPairMass_mono h hb
      _ = _ := by rw [laggedPairMass_add,laggedPairMass_const,laggedPairMass_eval,laggedVisitBound]; ring

/-- The active mass over a bin is bounded by the sum of unrestricted inner prefixes
and their two repeated extreme tails, with one free transition. -/
theorem laggedActive_le_visitBound {B : Set ℝ} {w c : ℝ} {g : ℝ → ℝ}
    (hg : ∀ x, 0 ≤ g x) (hc : 0 ≤ c) (hgi : ∀ x, |x| ≤ 43/50 → c ≤ g x)
    (hB : ∀ z ∈ B, 3*z ∈ Icc (13821/18432:ℝ) (13827/18432))
    (P : List ℝ) (hbin : ∀ z ∈ B, |z-w| ≤ 1/((4:ℝ)^P.length*2048)) :
    c*laggedActiveMass B P ≤ laggedInitialMass (3*w) (laggedVisitBound (3*w) g P) := by
  unfold laggedActiveMass laggedInitialMass
  rw [mul_left_comm c]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have h := laggedVisited_le_visitBound (B := B) (w := w) hg hc hgi hB hbin P 0
    (by simp) (laggedActiveSeed j) (laggedMotion_seed w j)
  have he : (fun ds => if laggedWitness B (laggedActiveSeed j) ds then (1:ℝ) else 0) =
      laggedVisitPayoff B (laggedActiveSeed j) := by
    funext ds
    simp only [laggedVisitPayoff, laggedVisited_seed_iff B hB j ds]
  rw [he]
  exact h

end Favard
