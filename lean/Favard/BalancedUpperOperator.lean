import Favard.BalancedUpperGeometry
import Favard.BalancedUpperPacking
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.Floor

/-! Interpret the checked linear spline as a test for the tilted operator. -/
namespace Favard.BalancedRows

open Set
open scoped BigOperators

noncomputable section

/-- Signed alphabet used by the geometric transfer. -/
def transferStep (d : Fin 3) : ℝ := (d.val:ℝ)-1

def classWeight (r : UpperRow) (i j : Fin 3) : ℕ :=
  if i=1 ∧ j=1 then r.origin else
  if i=1 ∨ j=1 then r.single else
  if i=j then r.same else r.opposite

def operatorProfile (r : UpperRow) (x : ℝ) : ℝ := upperSpline r (4608*x)

theorem measurable_operatorProfile (r : UpperRow) : Measurable (operatorProfile r) := by
  have hc : Continuous (fun x : ℝ => 4608*x/48) := by fun_prop
  have hf : Measurable (fun y : ℝ => (⌊y⌋:ℝ)) :=
    (measurable_of_countable (fun j : ℤ => (j:ℝ))).comp Int.measurable_floor
  have ha : Measurable (fun y : ℝ => upperKnots r ⌊y⌋) :=
    (measurable_of_countable (upperKnots r)).comp Int.measurable_floor
  have hb : Measurable (fun y : ℝ => upperKnots r (⌊y⌋+1)) :=
    (measurable_of_countable (fun j : ℤ => upperKnots r (j+1))).comp Int.measurable_floor
  have hd := (measurable_id : Measurable (fun y : ℝ => y)).sub hf
  have hk : Measurable (knotSpline (upperKnots r)) :=
    ((measurable_const.sub hd).mul ha).add (hd.mul hb)
  have hm := hk.comp hc.measurable
  exact Measurable.ite (measurableSet_le (continuous_abs.comp hc).measurable measurable_const)
    hm measurable_const

theorem operatorProfile_nonneg (r : UpperRow) (x : ℝ) : 0 ≤ operatorProfile r x :=
  closedSpline_nonneg 96 _ (upperKnots_nonneg r) _

theorem operatorProfile_outside (r : UpperRow) {x : ℝ} (hx : 1 < |x|) :
    operatorProfile r x = 0 := by
  have h : ¬ |4608*x/48| ≤ (96:ℝ) := by
    rw [show (4608:ℝ)*x/48 = 96*x by ring, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤96)]
    linarith only [hx]
  simp [operatorProfile,upperSpline,closedSpline,h]

private theorem shiftSpline_neg (r : UpperRow) (c o : ℤ) (U X : ℝ) :
    shiftSpline r c o U (-X) = shiftSpline r (-c) (-o) U X := by
  have he : (-X+(c:ℝ)*U+12*o)/12 = -((X+((-c:ℤ):ℝ)*U+12*((-o:ℤ):ℝ))/12) := by
    push_cast
    ring
  rw [shiftSpline,shiftSpline,he]
  unfold closedSpline
  rw [abs_neg,knotSpline_even _ (fun j => by simp [upperKnots])]

theorem realUpperNum_even (r : UpperRow) (U X : ℝ) :
    realUpperNum r U (-X) = realUpperNum r U X := by
  simp only [realUpperNum,shiftSpline_neg,neg_zero,neg_neg]
  ring

theorem realUpper_of_wall_abs (r : UpperRow) (hr : wallCheck r) {U X : ℝ}
    (hU : U ∈ Icc 1727 1728) (hX : |X| ≤ 4608) :
    (r.denominator:ℝ)*realUpperNum r U X ≤ (r.numerator:ℝ)*upperSpline r X := by
  rcases le_total 0 X with h|h
  · exact realUpper_of_wall r hr hU ⟨h,by simpa [abs_of_nonneg h] using hX⟩
  · have hb := realUpper_of_wall r hr hU
      (X := -X) ⟨by linarith,by simpa [abs_of_nonpos h] using hX⟩
    simpa only [realUpperNum_even,upperSpline_even] using hb

private theorem operatorProfile_shift (r : UpperRow) (u x : ℝ) (i j : Fin 3) :
    operatorProfile r (4*x+transferStep i*u+transferStep j*(3-u)) =
      shiftSpline r ((i.val:ℤ)-j.val) (288*((j.val:ℤ)-1)) (1152*u) (4608*x) := by
  unfold operatorProfile upperSpline shiftSpline transferStep
  push_cast
  congr 1
  ring

theorem realUpperNum_scaled (r : UpperRow) (u x : ℝ) :
    realUpperNum r (1152*u) (4608*x) =
      4 * ∑ i : Fin 3, ∑ j : Fin 3, (classWeight r i j:ℝ) *
        operatorProfile r (4*x+transferStep i*u+transferStep j*(3-u)) := by
  simp_rw [operatorProfile_shift]
  norm_num [realUpperNum,classWeight,Fin.sum_univ_three]
  ring

private theorem arg_outside (u x a b : ℝ) (h₀ : 0 ≤ u) (h₁ : u ≤ 3)
    (ha : |a|≤1) (hb : |b|≤1) (hx : 1 < |x|) :
    1 < |4*x+a*u+b*(3-u)| := by
  have hs : |a*u+b*(3-u)| ≤ 3 := by
    have hh := abs_add_le (a*u) (b*(3-u))
    rw [abs_mul,abs_mul,abs_of_nonneg h₀,abs_of_nonneg (sub_nonneg.mpr h₁)] at hh
    have ha' := mul_le_mul_of_nonneg_right ha h₀
    have hb' := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h₁)
    linarith only [hh,ha',hb']
  have ht := abs_add_le (4*x+(a*u+b*(3-u))) (-(a*u+b*(3-u)))
  rw [add_neg_cancel_right,abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)] at ht
  rw [add_assoc]
  linarith only [ht,hs,hx]

private theorem step_abs (i : Fin 3) : |transferStep i| ≤ 1 := by
  fin_cases i <;> norm_num [transferStep]

/-- Real-space upper spline inequality for any digit law with these
per-pair probability ceilings. -/
theorem scaled_upper_of_wall (r : UpperRow) (hr : wallCheck r)
    (hd : 0 < r.denominator) (p : Fin 3 → Fin 3 → ℝ)
    (hp : ∀ i j, p i j ≤ (classWeight r i j:ℝ)/1000000)
    {u : ℝ} (hu : 1152*u ∈ Icc 1727 1728) (x : ℝ) :
    (4 * ∑ i : Fin 3, ∑ j : Fin 3, p i j *
      operatorProfile r (4*x+transferStep i*u+transferStep j*(3-u))) ≤
      ((r.numerator:ℝ)/(1000000*r.denominator))*operatorProfile r x := by
  by_cases hx : |x| ≤ 1
  · have hX : |4608*x|≤4608 := by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4608)]
      linarith only [hx]
    have hbound := realUpper_of_wall_abs r hr hu hX
    have hd' : (0:ℝ) < r.denominator := by exact_mod_cast hd
    have hbd : realUpperNum r (1152*u) (4608*x) ≤ (r.numerator/r.denominator:ℝ)*operatorProfile r x := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hd']
      change realUpperNum r (1152*u) (4608*x)*(r.denominator:ℝ) ≤ r.numerator*upperSpline r (4608*x)
      simpa only [mul_comm (realUpperNum r (1152*u) (4608*x))] using hbound
    calc
      _ ≤ 4 * ∑ i : Fin 3, ∑ j : Fin 3, ((classWeight r i j:ℝ)/1000000) *
        operatorProfile r (4*x+transferStep i*u+transferStep j*(3-u)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_right (hp i j) (operatorProfile_nonneg r _)
      _ = realUpperNum r (1152*u) (4608*x)/1000000 := by
        rw [realUpperNum_scaled, mul_div_assoc]
        simp only [div_eq_mul_inv,Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ _ := by
        have h := div_le_div_of_nonneg_right hbd (by norm_num : (0:ℝ)≤1000000)
        convert h using 1
        ring
  · have h₀ : 0≤u := by linarith only [hu.1]
    have h₁ : u≤3 := by linarith only [hu.2]
    have h₀' (i j : Fin 3) :
        operatorProfile r (4*x+transferStep i*u+transferStep j*(3-u)) = 0 :=
      operatorProfile_outside r (arg_outside u x _ _ h₀ h₁ (step_abs i) (step_abs j) (lt_of_not_ge hx))
    simp only [h₀',mul_zero,Finset.sum_const_zero,operatorProfile_outside r (lt_of_not_ge hx),le_refl]

theorem profile_ge_one (r : UpperRow) (hr : knotPositive r) {x : ℝ} (hx : |x| ≤ 1) :
    1 ≤ operatorProfile r x := by
  let y := 96*x
  have hY : |y| ≤ 96 := by
    rw [show y=96*x by rfl,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤96)]
    linarith only [hx]
  have hEq : operatorProfile r x = knotSpline (upperKnots r) y := by
    unfold operatorProfile upperSpline
    rw [show (4608:ℝ)*x/48=y by dsimp [y]; ring, closedSpline,ite_eq_left (by exact hY)]
  rw [hEq]
  have hkBound (k : ℤ) (hk : -(96:ℤ) ≤ k ∧ k ≤ 96) : 1 ≤ upperKnots r k := by
    have hkn : k.natAbs < 97 := by omega
    unfold upperKnots
    exact_mod_cast hr k.natAbs hkn
  by_cases hy : y=96
  · rw [show y=(96:ℤ) by simpa using hy,knotSpline_int]
    exact hkBound 96 (by decide)
  let k := ⌊y⌋
  have hk₀ : -(96:ℤ) ≤ k := Int.le_floor.mpr (by exact (abs_le.mp hY).1)
  have hk₁ : k < 96 := Int.floor_lt.mpr (by exact lt_of_le_of_ne (abs_le.mp hY).2 hy)
  have hyU : y ∈ unit k := ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩
  rw [knotSpline_in_unit _ hyU]
  have ht : y-(k:ℝ) ∈ Icc 0 1 := ⟨sub_nonneg.mpr hyU.1,by linarith only [hyU.2]⟩
  simpa only [mix_self] using mix_le ht (hkBound k ⟨hk₀,by omega⟩) (hkBound (k+1) ⟨by omega,by omega⟩)

theorem profile_le_wordSize (r : UpperRow) (x : ℝ) :
    operatorProfile r x ≤ 4294967296 := by
  have hk (j : ℤ) : upperKnots r j ≤ 4294967296 := by
    unfold upperKnots
    exact_mod_cast (Nat.mod_lt (r.knotsPacked >>> (32*j.natAbs)) (by decide : 0 < 4294967296)).le
  let y := (4608:ℝ)*x/48
  by_cases hs : |y| ≤ (96:ℝ)
  · let k := ⌊y⌋
    have hy : y ∈ unit k := ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩
    have ht : y-(k:ℝ) ∈ Icc 0 1 := ⟨sub_nonneg.mpr hy.1,by linarith only [hy.2]⟩
    have hy' : operatorProfile r x = knotSpline (upperKnots r) y := by
      unfold operatorProfile upperSpline closedSpline
      exact ite_eq_left hs
    rw [hy',knotSpline_in_unit _ hy]
    simpa only [mix_self] using mix_le ht (hk k) (hk (k+1))
  · have hy' : operatorProfile r x = 0 := by
      unfold operatorProfile upperSpline closedSpline
      exact ite_eq_right hs
    rw [hy']
    norm_num

theorem profile_controls (r : UpperRow) (hr : knotPositive r) :
    Measurable (operatorProfile r) ∧
    (∀ x, 0 ≤ operatorProfile r x ∧ operatorProfile r x ≤ 4294967296) ∧
    (∀ x, |x| ≤ 1 → 1 ≤ operatorProfile r x) ∧ (∀ x, 1 < |x| → operatorProfile r x=0) :=
  ⟨measurable_operatorProfile r, fun x => ⟨operatorProfile_nonneg r x, profile_le_wordSize r x⟩,
    fun _ hx => profile_ge_one r hr hx, fun _ hx => operatorProfile_outside r hx⟩

theorem bound_to_exp (r : UpperRow) {nu : ℝ} (hnu : 0 ≤ nu)
    (hfactor : ((r.numerator:ℝ)/(1000000*r.denominator)) =
      ∑ j ∈ Finset.range 5, nu^j/j.factorial) (x : ℝ) :
    (((r.numerator:ℝ)/(1000000*r.denominator))*operatorProfile r x) ≤
      Real.exp nu * operatorProfile r x := by
  rw [hfactor]
  exact mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg hnu 5) (operatorProfile_nonneg r x)

theorem balancedDelta_in_strip {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ ≤ 19/92160) :
    1152*(3/2-δ) ∈ Icc 1727 1728 := ⟨by linarith only [h₁],by linarith only [h₀]⟩

end

end Favard.BalancedRows

#print axioms Favard.BalancedRows.scaled_upper_of_wall
#print axioms Favard.BalancedRows.profile_controls
#print axioms Favard.BalancedRows.bound_to_exp
