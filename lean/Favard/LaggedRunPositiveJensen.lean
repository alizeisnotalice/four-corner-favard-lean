import Favard.LaggedRunPositiveFreeze
import Favard.TiltedPositiveSpatialTools

/-! Weighted Jensen and affine integration for actual delayed word masses. -/

noncomputable section
open Set Finset MeasureTheory Classical
namespace Favard

def LaggedWordIndex : List ℝ → Type
  | [] => Unit
  | _::P => LaggedPair × LaggedWordIndex P

instance laggedWordIndexFintype : (P : List ℝ) → Fintype (LaggedWordIndex P)
  | [] => inferInstanceAs (Fintype Unit)
  | _::P => by
    letI := laggedWordIndexFintype P
    exact inferInstanceAs (Fintype (LaggedPair × LaggedWordIndex P))

def laggedWordDecode : (P : List ℝ) → LaggedWordIndex P → List LaggedPair
  | [], _ => []
  | _::P, d => d.1::laggedWordDecode P d.2

def laggedWordWeight : (P : List ℝ) → LaggedWordIndex P → ℝ
  | [], _ => 1
  | h::P, d => laggedPairWeight h d.1 * laggedWordWeight P d.2

theorem laggedWordDecode_length (P : List ℝ) (d : LaggedWordIndex P) :
    (laggedWordDecode P d).length = P.length := by
  induction P with
  | nil => rfl
  | cons h P ih => simp [laggedWordDecode, ih]

theorem laggedWordWeight_nonneg (P : List ℝ) (d : LaggedWordIndex P) : 0 ≤ laggedWordWeight P d := by
  induction P with
  | nil => exact zero_le_one
  | cons h P ih => exact mul_nonneg (laggedPairWeight_nonneg _ _) (ih _)

theorem laggedWordMass_eq_sum (P : List ℝ) (F : List LaggedPair → ℝ) :
    laggedWordMass P F = ∑ ds : LaggedWordIndex P, laggedWordWeight P ds * F (laggedWordDecode P ds) := by
  induction P generalizing F with
  | nil =>
    change F [] = ∑ _ : Unit, (1:ℝ)*F []
    simp
  | cons h P ih =>
    change laggedPairMass h (fun d => laggedWordMass P fun ds => F (d::ds)) =
      ∑ d : LaggedPair × LaggedWordIndex P,
        (laggedPairWeight h d.1*laggedWordWeight P d.2)*F (d.1::laggedWordDecode P d.2)
    unfold laggedPairMass
    conv_rhs => rw [Fintype.sum_prod_type]
    simp_rw [ih,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

abbrev LaggedSeedIndex (P : List ℝ) := DifferenceDigit × LaggedWordIndex P

def laggedSeedWeight (P : List ℝ) (d : LaggedSeedIndex P) : ℝ := laggedWordWeight P d.2/16

theorem laggedSeedWeight_nonneg (P : List ℝ) (d : LaggedSeedIndex P) : 0 ≤ laggedSeedWeight P d :=
  div_nonneg (laggedWordWeight_nonneg P d.2) (by norm_num)

theorem laggedSeedMass_eq_sum (P : List ℝ) (F : DifferenceDigit → List LaggedPair → ℝ) :
    laggedSeedMass P F = ∑ d : LaggedSeedIndex P, laggedSeedWeight P d*F d.1 (laggedWordDecode P d.2) := by
  unfold laggedSeedMass
  conv_rhs => rw [Fintype.sum_prod_type]
  simp_rw [laggedWordMass_eq_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    change (1/16:ℝ)*(laggedWordWeight P j*F i (laggedWordDecode P j)) =
      (laggedWordWeight P j/16)*F i (laggedWordDecode P j)
    ring

def laggedActiveWeight (P : List ℝ) (B : Set ℝ) (d : LaggedSeedIndex P) : ℝ :=
  if laggedWitness B (laggedActiveSeed d.1) (laggedWordDecode P d.2) then laggedSeedWeight P d else 0

theorem laggedActiveWeight_nonneg (P : List ℝ) (B : Set ℝ) (d : LaggedSeedIndex P) :
    0 ≤ laggedActiveWeight P B d := by
  unfold laggedActiveWeight
  split_ifs
  · exact laggedSeedWeight_nonneg P d
  · exact le_rfl

theorem laggedActiveMass_eq_sum (P : List ℝ) (B : Set ℝ) :
    laggedActiveMass B P = ∑ d : LaggedSeedIndex P, laggedActiveWeight P B d := by
  change laggedSeedMass P _ = _
  rw [laggedSeedMass_eq_sum]
  apply Finset.sum_congr rfl
  intro d _
  unfold laggedActiveWeight
  split_ifs <;> simp

def laggedSeedPath (P : List ℝ) (d : LaggedSeedIndex P) : LaggedState :=
  laggedFollow (laggedWordDecode P d.2) (laggedActiveSeed d.1)

theorem laggedFollow_affine_lower (ds : List LaggedPair) (n : ℕ) {s : LaggedState} {a b : ℝ}
    (hs : ∀ z, s z = a*z+b) (ha : 10*(4:ℝ)^n+2 ≤ a) :
    ∃ A B : ℝ, 10*(4:ℝ)^(n+ds.length)+2 ≤ A ∧ ∀ z, laggedFollow ds s z = A*z+B := by
  induction ds generalizing n s a b with
  | nil => exact ⟨a,b,by simpa using ha, hs⟩
  | cons d ds ih =>
    let a' := 4*a+3*(transferStep d.1-transferStep d.2)
    let b' := 4*b+3*transferStep d.2
    have hs' (z : ℝ) : laggedShiftFamily d s z = a'*z+b' := by
      unfold laggedShiftFamily
      rw [hs]
      dsimp [a',b']
      ring
    have hδ : -6 ≤ 3*(transferStep d.1-transferStep d.2) := by
      rcases d with ⟨i,j⟩
      fin_cases i <;> fin_cases j <;> norm_num [transferStep]
    have ha' : 10*(4:ℝ)^(n+1)+2 ≤ a' := by
      rw [pow_succ]
      dsimp [a']
      linarith only [ha,hδ]
    obtain ⟨A,B,hA,hAB⟩ := ih (n+1) hs' ha'
    exact ⟨A,B,by simpa only [List.length_cons, show n+(ds.length+1)=n+1+ds.length by omega] using hA, hAB⟩

theorem laggedSeedPath_affine (P : List ℝ) (d : LaggedSeedIndex P) :
    ∃ A B : ℝ, 10*(4:ℝ)^P.length ≤ A ∧ ∀ z, laggedSeedPath P d z = A*z+B := by
  let a := 3*(5+laggedDigit d.1)
  have ha : 10*(4:ℝ)^0+2 ≤ a := by
    dsimp [a]
    norm_num
    linarith only [(abs_le.mp (laggedDigit_abs_le d.1)).1]
  have hs (z : ℝ) : laggedActiveSeed d.1 z = a*z + (-3) := by
    unfold laggedActiveSeed
    dsimp [a]
    ring
  obtain ⟨A,B,hA,hAB⟩ := laggedFollow_affine_lower (laggedWordDecode P d.2) 0 hs ha
  exact ⟨A,B,by simp only [zero_add,laggedWordDecode_length] at hA; linarith only [hA],hAB⟩

/-- The integrable majorant after weighted Jensen, common to all children. -/
def laggedChildMajorant (P Q : List ℝ) (B : Set ℝ) (w : ℝ) (r : ℕ) (z : ℝ) : ℝ :=
  (laggedActiveMass B P)^(r-1) * ∑ d : LaggedSeedIndex P, laggedActiveWeight P B d *
    (laggedMixedTransfer (3*w) Q laggedWide (laggedSeedPath P d z))^r

theorem laggedChildMajorant_ge (P Q : List ℝ) {r : ℕ} (hr : 0 < r) (hv : Q.length ≤ P.length)
    {B C : Set ℝ} (hsub : C ⊆ B) (hwall : ∀ a ∈ B, 0 ≤ 3*a ∧ 3*a ≤ 3)
    {z w : ℝ} (hz : z ∈ C)
    (hC : ∀ a ∈ C, ∀ b ∈ C, |a-b| ≤ 1/((4:ℝ)^(P.length+Q.length)*2048))
    (hB : ∀ a ∈ B, |a-w| ≤ 1/((4:ℝ)^P.length*2048)) :
    laggedActiveMass C (P++Q)^r ≤ laggedChildMajorant P Q B w r z := by
  let F (d : LaggedSeedIndex P) := laggedMixedTransfer (3*w) Q laggedWide (laggedSeedPath P d z)
  have hA : 0 ≤ laggedActiveMass C (P++Q) := by
    rw [laggedActiveMass_eq_sum]
    exact sum_nonneg fun d _ => laggedActiveWeight_nonneg _ _ d
  have hp := laggedChild_active_le_frozen P Q hv hsub hwall hz hC hB
  rw [laggedSeedMass_eq_sum] at hp
  have h' : laggedActiveMass C (P++Q) ≤ ∑ d : LaggedSeedIndex P, laggedActiveWeight P B d * F d := by
    refine hp.trans_eq (sum_congr rfl fun d _ => ?_)
    unfold laggedActiveWeight F laggedSeedPath
    split_ifs <;> simp
  apply (pow_le_pow_left₀ hA h' _).trans
  rw [laggedChildMajorant, laggedActiveMass_eq_sum]
  exact TiltedPositiveSpatialTools.weighted_pow_le hr (laggedActiveWeight P B) F
    (fun d _ => laggedActiveWeight_nonneg P B d)
    (fun d _ => laggedMixedTransfer_nonneg _ _ laggedWide_nonneg _)

/-- Integrating the common majorant pays for all children. -/
theorem laggedChildMajorant_integral (P Q : List ℝ) (B : Set ℝ) (w : ℝ) {r : ℕ} (hr : 0 < r)
    (hf : Integrable (fun x => (laggedMixedTransfer (3*w) Q laggedWide x)^r)) :
    IntegrableOn (laggedChildMajorant P Q B w r) B ∧
      (∫ z in B, laggedChildMajorant P Q B w r z) ≤
        laggedActiveMass B P^r *
          ((10*(4:ℝ)^P.length)⁻¹*∫ x, (laggedMixedTransfer (3*w) Q laggedWide x)^r) := by
  let A := laggedActiveMass B P
  let F := laggedMixedTransfer (3*w) Q laggedWide
  have hF (x : ℝ) : 0 ≤ (F x)^r := pow_nonneg (laggedMixedTransfer_nonneg _ _ laggedWide_nonneg _) _
  let S := ∫ x, (F x)^r
  let R : ℝ := (10*(4:ℝ)^P.length)⁻¹*S
  have hS : 0 ≤ S := integral_nonneg hF
  have hA : 0 ≤ A := by
    rw [show A = laggedActiveMass B P from rfl,laggedActiveMass_eq_sum]
    exact sum_nonneg fun d _ => laggedActiveWeight_nonneg _ _ d
  have hlocal (d : LaggedSeedIndex P) :
      IntegrableOn (fun z => (F (laggedSeedPath P d z))^r) B ∧
      (∫ z in B, (F (laggedSeedPath P d z))^r) ≤ R := by
    obtain ⟨a,b,ha,hab⟩ := laggedSeedPath_affine P d
    have hap : 0 < a := (by positivity : 0 < 10*(4:ℝ)^P.length).trans_le ha
    have hI := TiltedPositiveSpatialTools.integral_affine_le hf hF hap.ne' b B
    simp only [hab]
    refine ⟨hI.1,hI.2.trans ?_⟩
    rw [abs_of_pos hap]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ha) hS
  have hI (d : LaggedSeedIndex P) : IntegrableOn
      (fun z => laggedActiveWeight P B d*(F (laggedSeedPath P d z))^r) B :=
    (hlocal d).1.const_mul _
  have hsum : IntegrableOn (fun z => ∑ d : LaggedSeedIndex P,
      laggedActiveWeight P B d*(F (laggedSeedPath P d z))^r) B :=
    integrable_finsetSum _ (fun d _ => hI d)
  refine ⟨hsum.const_mul _,?_⟩
  change (∫ z in B, A^(r-1)*∑ d : LaggedSeedIndex P,
      laggedActiveWeight P B d*(F (laggedSeedPath P d z))^r) ≤ A^r*R
  rw [integral_const_mul,integral_finsetSum _ (fun d _ => hI d)]
  have he : A^(r-1)*A=A^r := by rw [← pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hr.ne')]
  calc
    _ ≤ A^(r-1)*∑ d : LaggedSeedIndex P, laggedActiveWeight P B d*R := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hA _)
      apply sum_le_sum
      intro d _
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hlocal d).2 (laggedActiveWeight_nonneg P B d)
    _ = _ := by rw [← sum_mul,← laggedActiveMass_eq_sum,← mul_assoc,he]

end Favard
