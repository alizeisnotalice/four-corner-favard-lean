import Favard.BalancedHistoryDiscCost
import Favard.BalancedHistoryHolder
import Favard.BalancedHistoryLawTable
import Favard.BalancedHistoryRecurrences

/-! One verified direction provides the full real recurrence contract. -/
noncomputable section
namespace Favard.BalancedSchedule

def advanceAlpha (i h : ℕ) : ℝ := 1/((i+magnitude h-1:Nat):ℝ)

def advanceOpponent (h : ℕ) : ℤ := -(magnitude h:ℤ)

private theorem discrepancy_nonneg_of_advance {i j k : ℤ} {α : ℝ} (hα : 0 < α)
    (hbal : (i:ℝ)+α*j=(1+α)*k) :
    0 ≤ tiltPsi i+α*tiltPsi j-(1+α)*tiltPsi k := by
  let A := 1+α
  let a := 1/A
  let b := α/A
  have hA : 0 < A := by dsimp [A]; linarith
  have ha : 0 < a := one_div_pos.mpr hA
  have hb : 0 < b := div_pos hα hA
  have hab : a+b=1 := by dsimp [a,b,A]; field_simp
  have hk : (k:ℝ)=a*i+b*j := by
    dsimp only [a,b]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,one_mul]
    exact (eq_div_iff hA.ne').mpr (by dsimp [A]; linarith only [hbal])
  have hg := tilt_discrepancy_nonneg ha hb hab hk
  have hnew := mul_nonneg hA.le hg
  have he : A*discrepancy i j k a b = tiltPsi i+α*tiltPsi j-(1+α)*tiltPsi k := by
    dsimp [discrepancy,a,b,A]
    field_simp
  rwa [he] at hnew

theorem advanceVerified {i h X old cap cut d : Nat} {current previous opposing : Law}
    (hi : 0 < i) (hd : 0 < d)
    (hc : checkDirection i h X old cap cut d current previous opposing = true)
    (hcur : LawEncloses current (i:ℤ)) (hprev : LawEncloses previous ((i:ℤ)-1))
    (hopp : LawEncloses opposing (advanceOpponent h)) :
    let α := advanceAlpha i h
    let j := advanceOpponent h
    (0 < α ∧ (i:ℝ)+α*j=(1+α)*((i:ℤ)-1:ℤ)) ∧
    0 ≤ tiltPsi (i:ℤ)+α*tiltPsi j-(1+α)*tiltPsi ((i:ℤ)-1) ∧
    recurrenceCost α ((old:ℝ)/Q) ((cap:ℝ)/Q)
      (tiltPsi (i:ℤ)+α*tiltPsi j-(1+α)*tiltPsi ((i:ℤ)-1))
      ((cut:ℝ)/(1000*(d:ℝ))) < (X:ℝ)/Q := by
  let α := advanceAlpha i h
  let j := advanceOpponent h
  let k := i+magnitude h-1
  obtain ⟨hk,_,_⟩ := checkDirection_sound hd hc
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hα : 0 < α := one_div_pos.mpr hk'
  have hj : (j:ℝ) = -(magnitude h:ℝ) := by simp [j,advanceOpponent]
  have hk'' : (k:ℝ) = (i:ℝ)+magnitude h-1 := by
    dsimp only [k]
    rw [Nat.cast_sub (by omega : 1 ≤ i+magnitude h)]
    push_cast
    rfl
  have hb : (i:ℝ)+α*j = (1+α)*((i:ℤ)-1:ℤ) := by
    rw [hj]
    change (i:ℝ)+(1/(k:ℝ))*(-(magnitude h:ℝ)) =
      (1+1/(k:ℝ))*((i:ℤ)-1:ℤ)
    push_cast
    field_simp [hk'.ne']
    linarith only [hk'']
  refine ⟨⟨hα,hb⟩,discrepancy_nonneg_of_advance hα (by simpa using hb),?_⟩
  have hc' : tiltPsi (i:ℤ)+1 ≤ (current.psiHi:ℝ)/Q := by
    have h := hcur.2.1
    simp only [psiUpper,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,Rat.cast_one] at h
    linarith only [h]
  have hp' : (previous.psiLo:ℝ)/Q ≤ tiltPsi ((i:ℤ)-1)+1 := by
    have h := hprev.1
    simp only [psiLower,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,Rat.cast_one] at h
    linarith only [h]
  have ho' : tiltPsi (-(magnitude h:ℤ))+1 ≤ (opposing.psiHi:ℝ)/Q := by
    have h := hopp.2.1
    simp only [advanceOpponent,psiUpper,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,Rat.cast_one] at h
    linarith only [h]
  exact checkedDirection_actual hd hc hc' hp' ho' (le_refl _)
    (div_nonneg (Nat.cast_nonneg _) (by positivity)) (le_refl _)

end Favard.BalancedSchedule
