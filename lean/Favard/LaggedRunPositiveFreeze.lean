import Favard.LaggedActiveCertificates

/-! Freezing a short suffix above an actual active prefix. -/

noncomputable section
open Set Finset Classical
namespace Favard

theorem laggedWordMass_append (P Q : List ℝ) (F : List LaggedPair → ℝ) :
    laggedWordMass (P++Q) F =
      laggedWordMass P (fun ds => laggedWordMass Q (fun es => F (ds++es))) := by
  induction P generalizing F with
  | nil => rfl
  | cons h P ih => simp only [List.cons_append, laggedWordMass, ih]

theorem laggedFollow_append (ds es : List LaggedPair) (s : LaggedState) :
    laggedFollow (ds++es) s = laggedFollow es (laggedFollow ds s) := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih => exact ih (laggedShiftFamily d s)

theorem laggedMotion_follow {n : ℕ} {w : ℝ} {s : LaggedState} (hs : laggedMotion n w s)
    (ds : List LaggedPair) : laggedMotion (n+ds.length) w (laggedFollow ds s) := by
  induction ds generalizing n s with
  | nil => simpa only [List.length_nil,add_zero,laggedFollow] using hs
  | cons d ds ih =>
    have h := ih (laggedMotion_step hs d)
    rw [List.length_cons, show n+(ds.length+1)=n+1+ds.length by omega]
    exact h

private theorem laggedShift_difference (d : LaggedPair) :
    |3*(transferStep d.1-transferStep d.2)| ≤ 6 := by
  rcases d with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> norm_num [transferStep]

theorem laggedFollow_frozen_bound (ds : List LaggedPair) (s s' : LaggedState) (z w : ℝ) :
    |laggedFollow ds s z-laggedFollow ds s' w| ≤
      (4:ℝ)^ds.length*|s z-s' w|+(2*(4:ℝ)^ds.length-2)*|z-w| := by
  induction ds generalizing s s' with
  | nil => simp [laggedFollow]
  | cons d ds ih =>
    have hstep : |laggedShiftFamily d s z-laggedShiftFamily d s' w| ≤
        4*|s z-s' w|+6*|z-w| := by
      rw [show laggedShiftFamily d s z-laggedShiftFamily d s' w =
        4*(s z-s' w)+(3*(transferStep d.1-transferStep d.2))*(z-w) by
        unfold laggedShiftFamily; ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (4:ℝ))]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (laggedShift_difference d) (abs_nonneg _))
    apply (ih (laggedShiftFamily d s) (laggedShiftFamily d s')).trans
    have hi := mul_le_mul_of_nonneg_left hstep (show 0 ≤ (4:ℝ)^ds.length by positivity)
    simp only [List.length_cons,pow_succ]
    nlinarith only [hi]

/-- Word average with the initial law and the overall quarter factor. -/
def laggedSeedMass (P : List ℝ) (F : DifferenceDigit → List LaggedPair → ℝ) : ℝ :=
  (1/16) * ∑ j : DifferenceDigit, laggedWordMass P (F j)

theorem laggedSeedMass_mono (P : List ℝ) {F G : DifferenceDigit → List LaggedPair → ℝ}
    (h : ∀ j ds, ds.length = P.length → F j ds ≤ G j ds) :
    laggedSeedMass P F ≤ laggedSeedMass P G :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => laggedWordMass_mono _ (h j)) (by norm_num)

theorem laggedSeedMass_append (P Q : List ℝ) (F : DifferenceDigit → List LaggedPair → ℝ) :
    laggedSeedMass (P++Q) F =
      laggedSeedMass P (fun j ds => laggedWordMass Q fun es => F j (ds++es)) := by
  simp only [laggedSeedMass, laggedWordMass_append]

def laggedWide : ℝ → ℝ := (Icc (-3:ℝ) 3).indicator (fun _ => 1)

theorem laggedWide_nonneg (x : ℝ) : 0 ≤ laggedWide x := by
  unfold laggedWide
  by_cases h : x ∈ Icc (-3:ℝ) 3 <;> simp [h]

private theorem laggedChild_frozen {P Q : List ℝ} (hv : Q.length ≤ P.length)
    {B C : Set ℝ} (hsub : C ⊆ B)
    {z w y : ℝ} (hz : z ∈ C) (hy : y ∈ C)
    (hC : ∀ a ∈ C, ∀ b ∈ C, |a-b| ≤ 1/((4:ℝ)^(P.length+Q.length)*2048))
    (hB : ∀ a ∈ B, |a-w| ≤ 1/((4:ℝ)^P.length*2048))
    (j : DifferenceDigit) {ds es : List LaggedPair}
    (hd : ds.length = P.length) (he : es.length = Q.length)
    (hact : |laggedFollow (ds++es) (laggedActiveSeed j) y| ≤ 1) :
    |laggedFollow es (fun _ => laggedFollow ds (laggedActiveSeed j) z) w| ≤ 3 := by
  let s := laggedActiveSeed j
  let f := laggedFollow (ds++es) s
  let yfr := laggedFollow es (fun _ => laggedFollow ds s z) w
  have hp : |f y| ≤ 1 := hact
  have htotal : (ds++es).length = P.length+Q.length := by simp [hd,he]
  have hm : laggedMotion (P.length+Q.length) y f := by
    simpa only [htotal,zero_add,f] using laggedMotion_follow (laggedMotion_seed y j) (ds++es)
  have hmove : |f z-f y| ≤ 20/2048 := by
    calc
      _ ≤ (20*(4:ℝ)^(P.length+Q.length)-2)*|z-y| := hm z
      _ ≤ 20*(4:ℝ)^(P.length+Q.length)*|z-y| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ 20*(4:ℝ)^(P.length+Q.length)*(1/((4:ℝ)^(P.length+Q.length)*2048)) :=
        mul_le_mul_of_nonneg_left (hC z hz y hy) (by positivity)
      _ = _ := by field_simp
  have hf : |f z-yfr| ≤ 2/2048 := by
    have h1 := laggedFollow_frozen_bound es (laggedFollow ds s) (fun _ => laggedFollow ds s z) z w
    simp only [sub_self,abs_zero,mul_zero,zero_add,he] at h1
    have h2 : (4:ℝ)^Q.length ≤ (4:ℝ)^P.length :=
      pow_le_pow_right₀ (by norm_num) hv
    calc
      _ ≤ (2*(4:ℝ)^Q.length-2)*|z-w| := by
        simpa only [f,yfr,laggedFollow_append] using h1
      _ ≤ 2*(4:ℝ)^P.length*|z-w| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ 2*(4:ℝ)^P.length*(1/((4:ℝ)^P.length*2048)) :=
        mul_le_mul_of_nonneg_left (hB z (hsub hz)) (by positivity)
      _ = _ := by field_simp
  have hh : |yfr| ≤ |f z-yfr|+(|f z-f y|+|f y|) := by
    have h1 := abs_add_le (yfr-f z) (f z)
    have h2 := abs_add_le (f z-f y) (f y)
    rw [sub_add_cancel,abs_sub_comm yfr] at h1
    rw [sub_add_cancel] at h2
    linarith only [h1,h2]
  linarith only [hp,hmove,hf,hh]

/-- The one-block pointwise inequality before weighted Jensen. The prefix
may contain opposing laws. -/
theorem laggedChild_active_le_frozen (P Q : List ℝ) (hv : Q.length ≤ P.length)
    {B C : Set ℝ} (hsub : C ⊆ B) (hwall : ∀ a ∈ B, 0 ≤ 3*a ∧ 3*a ≤ 3)
    {z w : ℝ} (hz : z ∈ C)
    (hC : ∀ a ∈ C, ∀ b ∈ C, |a-b| ≤ 1/((4:ℝ)^(P.length+Q.length)*2048))
    (hB : ∀ a ∈ B, |a-w| ≤ 1/((4:ℝ)^P.length*2048)) :
    laggedActiveMass C (P++Q) ≤ laggedSeedMass P (fun j ds =>
      (if laggedWitness B (laggedActiveSeed j) ds then (1:ℝ) else 0) *
        laggedMixedTransfer (3*w) Q laggedWide (laggedFollow ds (laggedActiveSeed j) z)) := by
  change laggedSeedMass (P++Q) _ ≤ _
  rw [laggedSeedMass_append]
  apply laggedSeedMass_mono
  intro j ds hd
  let s := laggedActiveSeed j
  let f : LaggedState := fun _ => laggedFollow ds s z
  have h_eval := laggedWordMass_eval Q f w laggedWide
  change laggedWordMass Q (fun es => if laggedWitness C s (ds++es) then 1 else 0) ≤
    (if laggedWitness B s ds then 1 else 0)*laggedMixedTransfer (3*w) Q laggedWide (f w)
  rw [← h_eval, ← laggedWordMass_mul]
  apply laggedWordMass_mono
  intro es he
  by_cases ha : laggedWitness C s (ds++es)
  · obtain ⟨y,hy,hfinal⟩ := ha
    have hpre : laggedWitness B s ds := by
      obtain ⟨hl,hu⟩ := hwall y (hsub hy)
      refine ⟨y,hsub hy,laggedFollow_starts_supported hl hu es (laggedFollow ds s) ?_⟩
      simpa only [laggedFollow_append] using hfinal
    have hf := laggedChild_frozen hv hsub hz hy hC hB j hd he hfinal
    have hh : laggedFollow es f w ∈ Icc (-3:ℝ) 3 := abs_le.mp hf
    simp only [ite_eq_left (show laggedWitness C s (ds++es) from ⟨y,hy,hfinal⟩),
      ite_eq_left hpre,laggedWide,indicator_of_mem hh,one_mul,le_refl]
  · simp only [ite_eq_right ha]
    exact mul_nonneg (by split_ifs <;> norm_num) (laggedWide_nonneg _)

end Favard
