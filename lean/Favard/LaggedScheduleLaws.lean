import Favard.LaggedScheduleVerified

/-! Real normalization and decay behind the directed rational law bounds. -/

noncomputable section
namespace Favard.LaggedSchedule
open BalancedSchedule

def psi (i : ℝ) : ℝ :=
  Real.log (weight ((1/2:ℝ)^(i/192)) ((3/2:ℝ)^(i/192))/4)

def decay (i : ℝ) : ℝ :=
  let a := (1/2:ℝ)^(i/192)
  let b := (3/2:ℝ)^(i/192)
  (-Real.log (squares a b/(weight a b)^2))/2

theorem DelayedLawBox.sound {b : DelayedLawBox} {i : ℤ} {law : Law} (h : b.Valid i law) :
    (psiLower law:ℝ) ≤ psi (i:ℝ) ∧ psi (i:ℝ) ≤ (psiUpper law:ℝ) ∧
      (dLower law:ℝ) ≤ decay (i:ℝ) := by
  obtain ⟨ha,hb,hl,hu,hd,hLo,hHi,hD⟩ := h
  let A := (1/2:ℝ)^((i:ℝ)/192)
  let B := (3/2:ℝ)^((i:ℝ)/192)
  have ha' : (b.a.lo:ℝ) ≤ A ∧ A ≤ (b.a.hi:ℝ) := by
    simpa only [A,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using PowerBox.sound (by norm_num) ha
  have hb' : (b.b.lo:ℝ) ≤ B ∧ B ≤ (b.b.hi:ℝ) := by
    simpa only [B,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using PowerBox.sound (by norm_num) hb
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hp : 0 < weight A B := by unfold weight; positivity
  have hlow : weight (b.a.lo:ℝ) (b.b.lo:ℝ) ≤ weight A B := by
    unfold weight; linarith only [ha'.1,hb'.1]
  have hhigh : weight A B ≤ weight (b.a.hi:ℝ) (b.b.hi:ℝ) := by
    unfold weight; linarith only [ha'.2,hb'.2]
  have hlo' : 0 < weight (b.a.lo:ℝ) (b.b.lo:ℝ) := by
    unfold weight
    have h₁ : (0:ℝ) ≤ b.a.lo := by exact_mod_cast ha.1
    have h₂ : (0:ℝ) ≤ b.b.lo := by exact_mod_cast hb.1
    positivity
  have hs : squares A B ≤ squares (b.a.hi:ℝ) (b.b.hi:ℝ) := by
    unfold squares
    gcongr <;> first | assumption | exact ha'.2 | exact hb'.2
  have hLo' : ((expLower (psiLower law)+radius (psiLower law):ℚ):ℝ) ≤
      weight (b.a.lo:ℝ) (b.b.lo:ℝ)/4 := by unfold weight; exact_mod_cast hLo
  have hHi' : weight (b.a.hi:ℝ) (b.b.hi:ℝ)/4 ≤
      ((expLower (psiUpper law)-radius (psiUpper law):ℚ):ℝ) := by unfold weight; exact_mod_cast hHi
  have hD' : squares (b.a.hi:ℝ) (b.b.hi:ℝ)/(weight (b.a.lo:ℝ) (b.b.lo:ℝ))^2 ≤
      ((expLower (-2*dLower law)-radius (-2*dLower law):ℚ):ℝ) := by
    unfold squares weight; exact_mod_cast hD
  change _ ≤ Real.log (weight A B/4) ∧ Real.log (weight A B/4) ≤ _ ∧
    _ ≤ -Real.log (squares A B/(weight A B)^2)/2
  refine ⟨(Real.le_log_iff_exp_le (by positivity)).mpr (((real_exp_enclosure hl).2.trans hLo').trans (by gcongr)),
    (Real.log_le_iff_le_exp (by positivity)).mpr ((show weight A B/4 ≤ _ by gcongr).trans
      (hHi'.trans (real_exp_enclosure hu).1)),?_⟩
  have hpos : 0 < squares A B := by unfold squares; positivity
  have hcmp : squares A B/(weight A B)^2 ≤
      squares (b.a.hi:ℝ) (b.b.hi:ℝ)/(weight (b.a.lo:ℝ) (b.b.lo:ℝ))^2 :=
    div_le_div₀ (hpos.le.trans hs) hs (by positivity) (pow_le_pow_left₀ hlo'.le hlow 2)
  have hlog := (Real.log_le_iff_le_exp (div_pos hpos (sq_pos_of_pos hp))).mpr
    (hcmp.trans (hD'.trans (real_exp_enclosure hd).1))
  push_cast at hlog
  linarith

theorem lawGrid_enclosures (i : Fin 193) :
    ((lawGrid[i.val]!.psiLo:ℝ)/Q)-1 ≤ psi (i.val:ℝ) ∧
    psi (i.val:ℝ) ≤ ((lawGrid[i.val]!.psiHi:ℝ)/Q)-1 ∧
    (lawGrid[i.val]!.d:ℝ)/Q ≤ decay (i.val:ℝ) := by
  simpa only [psiLower,psiUpper,dLower,Rat.cast_sub,Rat.cast_one,
    Rat.cast_div,Rat.cast_natCast,Int.cast_natCast] using DelayedLawBox.sound (lawGrid_valid i).2

theorem opponent_enclosures (h : Fin 4) :
    ((opponents[h.val]!.psiLo:ℝ)/Q)-1 ≤ psi (-(magnitude h.val:ℝ)) ∧
    psi (-(magnitude h.val:ℝ)) ≤ ((opponents[h.val]!.psiHi:ℝ)/Q)-1 ∧
    (opponents[h.val]!.d:ℝ)/Q ≤ decay (-(magnitude h.val:ℝ)) := by
  simpa only [psiLower,psiUpper,dLower,Rat.cast_sub,Rat.cast_one,
    Rat.cast_div,Rat.cast_natCast,Int.cast_natCast,Int.cast_neg] using DelayedLawBox.sound (opponents_valid h).2.2

end Favard.LaggedSchedule
