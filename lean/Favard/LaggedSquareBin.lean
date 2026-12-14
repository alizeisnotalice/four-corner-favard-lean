import Favard.LaggedSquareAffine
import Favard.LaggedActiveOpposing

/-! Actual mixed delayed increments on one bin, with the area bound
from a fixed-space majorant. -/
noncomputable section
open Set MeasureTheory Finset
open scoped Classical
namespace Favard

def laggedSuffixIncrement (h : ℝ) (b : ℕ) (z x : ℝ) : ℝ :=
  laggedMixedTransfer (3*z) (List.replicate (b+1) h) tent x -
    laggedMixedTransfer (3*z) (List.replicate b h) tent x

def laggedMixedIncrement (P : List ℝ) (h : ℝ) (b : ℕ) (z : ℝ) : ℝ :=
  laggedMixedTest (3*z) (P++List.replicate (b+1) h) tent -
    laggedMixedTest (3*z) (P++List.replicate b h) tent

theorem laggedMixedTransfer_off {U x : ℝ} (hU : U ∈ Set.Icc 0 3) (hx : 1 < |x|)
    (P : List ℝ) : laggedMixedTransfer U P tent x = 0 := by
  induction P generalizing x with
  | nil => exact laggedTent_zero hx
  | cons h P ih =>
    unfold laggedMixedTransfer laggedTiltedTransfer
    have he (i : Fin 3) : |transferStep i| ≤ 1 := by fin_cases i <;> norm_num [transferStep]
    have h' (i j : Fin 3) : |transferStep i*U+transferStep j*(3-U)| ≤ 3 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg hU.1,abs_of_nonneg (sub_nonneg.mpr hU.2)]
      linarith only [mul_le_of_le_one_left hU.1 (he i),
        mul_le_of_le_one_left (sub_nonneg.mpr hU.2) (he j)]
    have hout (i j : Fin 3) : 1 < |4*x+transferStep i*U+transferStep j*(3-U)| := by
      have hh := abs_sub (4*x+transferStep i*U+transferStep j*(3-U))
        (transferStep i*U+transferStep j*(3-U))
      simp only [sub_zero,show (4*x+transferStep i*U+transferStep j*(3-U))-
        (transferStep i*U+transferStep j*(3-U)) = 4*x by ring,
        abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)] at hh
      linarith only [hx,hh,h' i j]
    simp [ih (hx := hout _ _)]

theorem laggedSuffixIncrement_off {z x : ℝ} (hz : z ∈ Set.Icc 0 1) (hx : 1 < |x|)
    (h : ℝ) (b : ℕ) : laggedSuffixIncrement h b z x = 0 := by
  have hU : 3*z ∈ Set.Icc 0 3 := ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  simp only [laggedSuffixIncrement,laggedMixedTransfer_off hU hx,sub_self]

private theorem laggedMixedTest_append_eq_jointMass (P Q : List ℝ) (g : ℝ → ℝ) (z : ℝ) :
    laggedMixedTest (3*z) (P++Q) g =
      laggedJointMass P (fun j ds => laggedMixedTransfer (3*z) Q g (laggedFollow ds (laggedActiveSeed j) z)) := by
  unfold laggedJointMass laggedMixedTest laggedDigitAverage
  rw [← mul_assoc,show (1/4:ℝ)*(1/4) = 1/16 by norm_num]
  simp only [laggedWordMass_eval,laggedMixedTransfer_append]
  rfl

theorem laggedMixedIncrement_eq_active (P : List ℝ) (h : ℝ) (b : ℕ)
    {I : Set ℝ} (hI : I ⊆ Set.Icc 0 1) {z : ℝ} (hz : z ∈ I) :
    laggedMixedIncrement P h b z =
      laggedActiveTest I P (fun j ds => laggedSuffixIncrement h b z
        (laggedFollow ds (laggedActiveSeed j) z)) := by
  rw [laggedMixedIncrement, laggedMixedTest_append_eq_jointMass,
    laggedMixedTest_append_eq_jointMass, ← laggedJointMass_sub]
  unfold laggedActiveTest
  congr 1
  funext j ds
  by_cases hd : laggedWitness I (laggedActiveSeed j) ds
  · simp only [ite_eq_left hd,laggedSuffixIncrement]
  · rw [ite_eq_right hd]
    exact laggedSuffixIncrement_off (hI hz) (lt_of_not_ge fun hh => hd ⟨z,hz,hh⟩) h b

private theorem laggedActiveMass_nonneg (I : Set ℝ) (P : List ℝ) :
    0 ≤ laggedActiveMass I P :=
  laggedJointMass_nonneg P fun j ds _ => by split <;> norm_num

theorem laggedActiveTest_integral_le (P : List ℝ) (I : Set ℝ)
    {M : ℝ → ℝ} (hM : Integrable M) (hM₀ : ∀ u, 0 ≤ M u) :
    let W z := laggedActiveTest I P (fun j ds => M (laggedFollow ds (laggedActiveSeed j) z))
    IntegrableOn W I ∧ (∫ z in I,W z) ≤
      laggedActiveMass I P * ((kernelScale P.length/10)*(∫ u,M u)) := by
  let f (j : DifferenceDigit) (ds : List LaggedPair) (z : ℝ) :=
    if laggedWitness I (laggedActiveSeed j) ds then M (laggedFollow ds (laggedActiveSeed j) z) else 0
  have hf (j : DifferenceDigit) (ds : List LaggedPair) (_ : ds.length=P.length) :
      IntegrableOn (f j ds) I := by
    by_cases h : laggedWitness I (laggedActiveSeed j) ds
    · simpa [f,h] using (laggedFollow_seed_integral j ds I hM hM₀).1
    · simp [f,h]
  obtain ⟨hI,hint⟩ := laggedJointMass_integral (volume.restrict I) P f hf
  refine ⟨hI,?_⟩
  change (∫ z in I, laggedJointMass P (fun j ds => f j ds z)) ≤ _
  rw [hint]
  let A := (kernelScale P.length/10)*(∫ u,M u)
  have h := laggedJointMass_mul P A (fun j ds => if laggedWitness I (laggedActiveSeed j) ds then 1 else 0)
  rw [mul_comm, ← show laggedJointMass P (fun j ds =>
    if laggedWitness I (laggedActiveSeed j) ds then 1 else 0) = laggedActiveMass I P from rfl, ← h]
  apply laggedJointMass_mono P
  intro j ds hds
  by_cases hd : laggedWitness I (laggedActiveSeed j) ds
  · simpa [f,hd,A,hds] using (laggedFollow_seed_integral j ds I hM hM₀).2
  · simp [f,hd]

/-- The prefix estimate in the archive, with the exact mixed increment.
The deterministic denominator may refer to an earlier prefix. -/
theorem lagged_bin_weighted_affine (P : List ℝ) (h : ℝ) (b : ℕ)
    {I : Set ℝ} (hI : I ⊆ Set.Icc 0 1) (hmI : MeasurableSet I)
    {D : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hD : ∀ z ∈ I, 0 < D z)
    (hcount : ∀ z ∈ I, laggedActiveMass I P ≤ C*D z)
    {M : ℝ → ℝ} (hM : Integrable M) (hM₀ : ∀ u, 0 ≤ M u)
    (hbound : ∀ z ∈ I, ∀ u, laggedSuffixIncrement h b z u^2 ≤ M u) :
    (∫ z in I, (laggedMixedIncrement P h b z/D z)^2) ≤
      C^2*(kernelScale P.length/10)*(∫ u, M u) := by
  let A := laggedActiveMass I P
  let W z := laggedActiveTest I P (fun j ds => M (laggedFollow ds (laggedActiveSeed j) z))
  let F z := (laggedMixedIncrement P h b z/D z)^2
  have hA₀ : 0 ≤ A := laggedActiveMass_nonneg I P
  obtain ⟨hW,hWint⟩ := laggedActiveTest_integral_le P I hM hM₀
  have hR : 0 ≤ C^2*(kernelScale P.length/10)*(∫ u, M u) := by
    have hscale := kernelScale_pos P.length
    exact mul_nonneg (mul_nonneg (sq_nonneg C) (by positivity)) (integral_nonneg hM₀)
  have he (z) (hz : z ∈ I) : (laggedMixedIncrement P h b z)^2 ≤ A*W z := by
    rw [laggedMixedIncrement_eq_active P h b hI hz]
    refine (laggedActiveTest_jensen I P _).trans (mul_le_mul_of_nonneg_left ?_ hA₀)
    apply laggedJointMass_mono P
    intro j ds _
    by_cases hd : laggedWitness I (laggedActiveSeed j) ds
    · simpa [hd] using hbound z hz (laggedFollow ds (laggedActiveSeed j) z)
    · simp [hd]
  by_cases hF : IntegrableOn F I
  · rcases hA₀.eq_or_lt with heq|hA
    · have hZ (z) (hz : z ∈ I) : F z = 0 := by
        have he' := he z hz
        rw [← heq, zero_mul] at he'
        have hinc : laggedMixedIncrement P h b z = 0 := by nlinarith only [he']
        simp [F,hinc]
      change (∫ z in I, F z) ≤ _
      rw [setIntegral_congr_fun hmI hZ,integral_zero]
      exact hR
    · let K := C^2/A
      have hK : 0 ≤ K := by dsimp [K]; positivity
      have hf (z) (hz : z ∈ I) : F z ≤ K*W z := by
        unfold F
        rw [div_pow]
        have ha : A/D z ≤ C := (div_le_iff₀ (hD z hz)).2 (hcount z hz)
        have hb := pow_le_pow_left₀ (div_nonneg hA₀ (hD z hz).le) ha 2
        have hW₀ : 0 ≤ W z := laggedJointMass_nonneg P fun j ds _ => by
          by_cases hd : laggedWitness I (laggedActiveSeed j) ds
          · simpa [hd] using hM₀ (laggedFollow ds (laggedActiveSeed j) z)
          · simp [hd]
        calc
          _ ≤ A*W z/(D z)^2 := div_le_div_of_nonneg_right (he z hz) (sq_nonneg _)
          _ = (A/D z)^2 * (W z/A) := by field_simp [(hD z hz).ne',hA.ne']
          _ ≤ C^2*(W z/A) := mul_le_mul_of_nonneg_right hb (by positivity)
          _ = _ := by dsimp [K]; ring
      change (∫ z in I,F z) ≤ _
      have hmono := setIntegral_mono_on hF (hW.const_mul K) hmI hf
      rw [integral_const_mul] at hmono
      refine hmono.trans ((mul_le_mul_of_nonneg_left hWint hK).trans_eq ?_)
      dsimp only [K,A]
      change C^2/A*(A*(kernelScale P.length/10 * ∫ u,M u)) = _
      field_simp [hA.ne'] <;> ring
  · change (∫ z in I,F z) ≤ _
    rw [integral_undef hF]
    exact hR

end Favard
#print axioms Favard.laggedMixedIncrement_eq_active
#print axioms Favard.lagged_bin_weighted_affine
