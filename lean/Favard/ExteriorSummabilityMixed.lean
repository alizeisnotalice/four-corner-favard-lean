import Favard.ExteriorSummabilityHistory

/-! A fourth-power form of the two Cauchy–Schwarz estimates in the p=2 reciprocal bootstrap. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

/-- A single normalized additive majorant for a mixed fourth moment. -/
private theorem fourth_majorant {y x b c : ℝ} (l : ℕ) (hx : 0 ≤ x) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : y^4 ≤ x*b^2*c) : y ≤ exteriorMomentBase^l *
      (x/exteriorTau^l + b/exteriorRho^l + c/(exteriorRho^l)^2) := by
  let A := x/exteriorTau^l
  let B := b/exteriorRho^l
  let D := c/(exteriorRho^l)^2
  let M := A+B+D
  have hA : 0 ≤ A := div_nonneg hx (by positivity)
  have hB : 0 ≤ B := div_nonneg hb (by positivity)
  have hD : 0 ≤ D := div_nonneg hc (by positivity)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hrat : exteriorMomentBase^4 = exteriorTau*exteriorRho^4 := by
    rw [exteriorMomentBase,mul_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 9/16)]; norm_num
  have he : (exteriorMomentBase^l)^4 = exteriorTau^l*(exteriorRho^l)^4 := by
    rw [← pow_mul,mul_comm l, pow_mul,hrat,mul_pow,← pow_mul,mul_comm 4,pow_mul]
  have heq : x*b^2*c = (exteriorMomentBase^l)^4*(A*B^2*D) := by
    rw [he]; dsimp [A,B,D]; field_simp
  have hnear : A*B^2*D ≤ M*M^2*M := by
    gcongr <;> dsimp [M] <;> linarith
  apply le_of_pow_le_pow_left₀ (show 4 ≠ 0 by decide) (mul_nonneg (pow_nonneg exteriorMomentBase_mem.1.le _) hM)
  change y^4 ≤ (exteriorMomentBase^l*M)^4
  rw [mul_pow]; rw [heq] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hnear.trans_eq (by ring)) (by positivity))

def reciprocalBlockX (k m : ℕ) (t : ℝ) := (energyIncrement (k+1) t-energyIncrement k t)/energyIncrement m t

def reciprocalBlockB (m n : ℕ) (t : ℝ) := exteriorT m t*exteriorQ m n t^2 +
  ∑ j ∈ Finset.Icc m n, exteriorQ j n t^2

def reciprocalBlockC (m n : ℕ) (t : ℝ) := exteriorT m t^2*exteriorQ m n t^2 + exteriorQ m n t^2

/-- Pointwise domination of the true reciprocal cost, with exponents arranged to preserve
`(9/16)^(1/4) * (2309/2000)` at the half-depth split. -/
theorem recipCost_fourth_majorant {k m : ℕ} (hm : m ≤ k+1) (l : ℕ) {t : ℝ} (ht : 1/2 < t) (hu : t ≤ 1) :
    recipCost t k ≤ (2*((k+1:ℕ):ℝ)+1)*exteriorMomentBase^l *
      ((reciprocalBlockX k m t)^2/exteriorTau^l + reciprocalBlockB m (k+1) t/exteriorRho^l +
        reciprocalBlockC m (k+1) t/(exteriorRho^l)^2) := by
  let n := k+1
  let X := |reciprocalBlockX k m t|
  let Q := exteriorQ m n t
  let T := exteriorT m t
  let z := max ((energyIncrement k t-energyIncrement n t)/energyIncrement k t) 0
  let y := exteriorT n t * z
  have hn (i : ℕ) := energyIncrement_pos i ht hu
  have hQ : 0 ≤ Q := div_nonneg (hn _).le (hn _).le
  have hT : 0 ≤ T := div_nonneg (zero_le_one.trans (exteriorHistory_one_le _ _)) (hn _).le
  have hX : 0 ≤ X := abs_nonneg _
  have hz : 0 ≤ z := le_max_right _ _
  have hz₂ : z^2 ≤ X*Q := by
    by_cases hlow : energyIncrement n t ≤ energyIncrement k t
    · have hz₁ : z ≤ 1 := max_le ((div_le_one (hn _)).mpr (by linarith [hn n])) zero_le_one
      have hw₀ := div_nonneg (sub_nonneg.mpr hlow) (hn k).le
      have he : X*Q = (energyIncrement k t-energyIncrement n t)/energyIncrement n t := by
        dsimp [X,reciprocalBlockX,Q,exteriorQ,n] at *
        rw [abs_div,abs_of_pos (hn m),abs_of_nonpos (sub_nonpos.mpr hlow)]
        field_simp [(hn m).ne',(hn (k+1)).ne']; ring
      rw [he]; apply (show z^2 ≤ z by nlinarith [mul_nonneg hz (sub_nonneg.mpr hz₁)]).trans
      rw [show z = _ from max_eq_left hw₀]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hlow) (hn _) hlow
    · have he : z=0 := max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith [le_of_not_ge hlow]) (hn k).le)
      rw [he,zero_pow (by decide)]; exact mul_nonneg hX hQ
  have h4 : z^4 ≤ X^2*Q^2 := by convert! pow_le_pow_left₀ (sq_nonneg z) hz₂ 2 using 1 <;> ring
  let b := reciprocalBlockB m n t
  let c := reciprocalBlockC m n t
  have hsum : 0 ≤ ∑ j ∈ Finset.Icc m n, exteriorQ j n t^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hb0 : 0 ≤ b := add_nonneg (mul_nonneg hT (sq_nonneg _)) hsum
  have hc0 : 0 ≤ c := add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hmix : y^4 ≤ X^2*b^2*c := by
    calc
      _ ≤ (exteriorT n t)^4*(X^2*Q^2) := by dsimp [y]; rw [mul_pow]; gcongr
      _ ≤ _ := by
        rcases exteriorHistory_split hm t with h | ⟨j,hj,h⟩
        · have ho : exteriorT n t = T*Q := by dsimp [T,Q,exteriorT,exteriorQ]; rw [h]; field_simp [(hn m).ne']
          rw [ho,show (T*Q)^4*(X^2*Q^2) = X^2*(T*Q^2)^2*(T^2*Q^2) by ring]
          have h₁ : T*Q^2 ≤ b := le_add_of_nonneg_right hsum
          have h₂ : T^2*Q^2 ≤ c := le_add_of_nonneg_right (sq_nonneg _)
          gcongr
        · let q := exteriorQ j n t
          have he : exteriorT n t = q := by change exteriorHistory n t/_ = _; rw [h]; rfl
          have hj' : q^2 ≤ b := (Finset.single_le_sum (f:=fun j => exteriorQ j n t^2) (fun _ _ => sq_nonneg _) hj).trans
            (le_add_of_nonneg_left (mul_nonneg hT (sq_nonneg _)))
          have hh : Q^2 ≤ c := le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          rw [he,show q^4*(X^2*Q^2) = X^2*(q^2)^2*(Q^2) by ring]; gcongr
  have hy := fourth_majorant l (sq_nonneg X) hb0 hc0 hmix
  have hN : energy n t ≤ (2*(n:ℝ)+1)*exteriorHistory n t := by
    have h := sum_le_sum (s := range n) (fun j hj => exteriorHistory_dominates (mem_range.mp hj).le t)
    simp only [sum_const,card_range,nsmul_eq_mul] at h
    rw [energy_eq_sum]; nlinarith only [h, exteriorHistory_one_le n t]
  have hid : recipCost t k = energy n t/energyIncrement n t * z := by
    unfold recipCost; change energy n t * max _ 0 = _
    have hfrac : 1 / energyIncrement n t - 1 / energyIncrement k t =
        ((energyIncrement k t-energyIncrement n t)/energyIncrement k t) / energyIncrement n t := by field_simp [(hn n).ne',(hn k).ne']
    have hmz : z/energyIncrement n t = max (((energyIncrement k t-energyIncrement n t)/energyIncrement k t)/energyIncrement n t) 0 := by
      dsimp [z]; simpa only [zero_div] using (max_div_div_right (a := (energyIncrement k t-energyIncrement n t)/energyIncrement k t) (b := 0) (hn n).le).symm
    rw [hfrac, ← hmz]; ring
  rw [hid]; apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hN (hn n).le) hz).trans
  change _ ≤ (2*(n:ℝ)+1)*exteriorMomentBase^l*_
  rw [mul_div_assoc, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [X,sq_abs,y,exteriorT,b,c,n] using hy

end Favard
