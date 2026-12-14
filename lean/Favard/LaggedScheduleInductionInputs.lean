import Favard.LaggedScheduleCaps
import Favard.BalancedHistoryUpperCut
import Favard.LaggedRunLaw

/-! Convert the selected deterministic or moment line and increment estimates
into a uniform opposing cap on the actual delayed finite word. -/

noncomputable section
open Finset
namespace Favard
open LaggedSchedule

def laggedSelectedLine (p : Fin 6) (h : Fin 4) (isLong : Bool)
    (F : ℕ → ℝ) (b : ℕ) (A w : ℝ) : Prop :=
  let l := layerData p
  let code := policy l h.val isLong
  (code = 0 → ∀ k ≤ b, F k ≤ A*Real.exp (((nu h.val:ℝ)/BalancedSchedule.Q)*k)) ∧
  (h.val < 3 → 4 ≤ code → code ≤ 12 → ∀ k ≤ b,
    F k ≤ A*Real.exp (((1-(l.left:ℝ)/1000000)/(code:ℝ))*w +
      (Real.log (((momentMillionths[h.val]!)[code-4]! : ℝ)/1000000)/(code:ℝ))*k))

def laggedCapPrefactor (A C : ℝ) (p : Fin 6) (h : Fin 4) (isLong : Bool) : ℝ :=
  let v := ((witness p h.val isLong).v:ℝ)/BalancedSchedule.Q
  let d := (opponents[h.val]!.d:ℝ)/BalancedSchedule.Q
  let ν := (nu h.val:ℝ)/BalancedSchedule.Q
  A*Real.exp v + C/(1-Real.exp (-(d-ν)/2))

def laggedUniformCapPrefactor (A C : ℝ) : ℝ :=
  1+∑ p : Fin 6, ∑ h : Fin 4, ∑ isLong : Bool, laggedCapPrefactor A C p h isLong

theorem laggedCapPrefactor_nonneg {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (p : Fin 6) (h : Fin 4) (isLong : Bool) : 0 ≤ laggedCapPrefactor A C p h isLong := by
  unfold laggedCapPrefactor
  have h := (witness_crossings p h isLong).2.1
  exact add_nonneg (mul_nonneg hA (Real.exp_pos _).le) (div_nonneg hC (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (by linarith only [h]))))

theorem laggedCapPrefactor_le_uniform {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (p : Fin 6) (h : Fin 4) (isLong : Bool) :
    laggedCapPrefactor A C p h isLong ≤ laggedUniformCapPrefactor A C := by
  let f := laggedCapPrefactor A C
  have hn := laggedCapPrefactor_nonneg hA hC
  have h₁ : f p h isLong ≤ ∑ k : Bool, f p h k :=
    single_le_sum (f:=f p h) (fun k _ => hn p h k) (mem_univ _)
  have h₂ : (∑ k : Bool, f p h k) ≤ ∑ j : Fin 4, ∑ k : Bool, f p j k :=
    single_le_sum (f:=fun j => ∑ k : Bool, f p j k) (fun j _ => sum_nonneg fun k _ => hn p j k) (mem_univ _)
  have h₃ : (∑ j : Fin 4, ∑ k : Bool, f p j k) ≤ ∑ i : Fin 6, ∑ j : Fin 4, ∑ k : Bool, f i j k :=
    single_le_sum (f:=fun i => ∑ j : Fin 4, ∑ k : Bool, f i j k)
      (fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => hn i j k) (mem_univ _)
  exact h₁.trans (h₂.trans (h₃.trans (le_add_of_nonneg_left zero_le_one)))

theorem laggedOpposing_cap_of_verified_line (p : Fin 6) (h : Fin 4) (isLong : Bool)
    {F : ℕ → ℝ} {m b : ℕ} {A C w : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hw : 0 ≤ w)
    (hm : laggedHistoryBeta*w ≤ m) (hmode : b ≤ m ∨ isLong = true)
    (hline : laggedSelectedLine p h isLong F b A w)
    (hinc : ∀ k < b,
      let d := (opponents[h.val]!.d:ℝ)/BalancedSchedule.Q
      let ν := (nu h.val:ℝ)/BalancedSchedule.Q
      |F (k+1)-F k| ≤ C*Real.exp
        (if k ≤ m then w/2-d*k else (w-(d+ν)*m-(d-ν)*k)/2)) :
    F b ≤ laggedUniformCapPrefactor A C*Real.exp (((witness p h.val isLong).cost:ℝ)/BalancedSchedule.Q*w) := by
  let W := witness p h.val isLong
  let a := (W.a:ℝ)/BalancedSchedule.Q
  let v := (W.v:ℝ)/BalancedSchedule.Q
  let t := (W.time:ℝ)/BalancedSchedule.Q
  let cap := (W.cost:ℝ)/BalancedSchedule.Q
  let d := (opponents[h.val]!.d:ℝ)/BalancedSchedule.Q
  let ν := (nu h.val:ℝ)/BalancedSchedule.Q
  obtain ⟨hν,hd,_,hshort,hlong,hcap⟩ := witness_crossings p h isLong
  have hline' : ∀ k ≤ b, F k ≤ A*Real.exp (a*w+v*k) := by
    intro k hk
    rcases witness_policy_real p h isLong with ⟨hcode,ha,hv⟩ | ⟨hidx,h₁,h₂,ha,hv⟩
    · have h := hline.1 hcode k hk
      dsimp only [a,v,W]
      rw [ha,hv,Nat.cast_zero,zero_div,zero_mul,zero_add]
      exact h
    · exact (hline.2 hidx h₁ h₂ k hk).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_right ha hw)
          (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg k)))) hA)
  have hmain := balancedUpperCut hA hC hw (show 0 ≤ v by dsimp [v]; positivity)
    (show 0 ≤ t by dsimp [t]; positivity) hν.le hd hm hmode hcap
    (hshort.trans hcap) (fun hh => (hlong hh).trans hcap) hline' hinc
  exact hmain.trans (mul_le_mul_of_nonneg_right (laggedCapPrefactor_le_uniform hA hC p h isLong)
    (Real.exp_pos _).le)

/-- The preceding cap at the opponent actually stored in the verified stage. -/
theorem laggedArchived_opponent_from_lines (p : Fin 6) {i : ℕ} (hi : i ≤ 192) (hi₀ : 0 < i)
    (isLong : Bool) (P : List ℝ) (b : ℕ) {x A C w : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hw : 0 ≤ w) (hm : laggedHistoryBeta*w ≤ P.length)
    (hmode : b ≤ P.length ∨ isLong = true)
    (hline : laggedSelectedLine p ⟨opponentIndex p i isLong,opponentIndex_lt p hi hi₀ isLong⟩
      isLong (fun k => laggedRunR P (opponent p i isLong) k x) b A w)
    (hinc : ∀ k < b,
      let op := opponentIndex p i isLong
      let d := (opponents[op]!.d:ℝ)/BalancedSchedule.Q
      let ν := (nu op:ℝ)/BalancedSchedule.Q
      |laggedRunR P (opponent p i isLong) (k+1) x-laggedRunR P (opponent p i isLong) k x| ≤
        C*Real.exp (if k ≤ P.length then w/2-d*k else (w-(d+ν)*P.length-(d-ν)*k)/2)) :
    laggedRunR P (opponent p i isLong) b x ≤
      laggedUniformCapPrefactor A C*Real.exp (LaggedSchedule.cap p i isLong*w) :=
  laggedOpposing_cap_of_verified_line p ⟨opponentIndex p i isLong,opponentIndex_lt p hi hi₀ isLong⟩
    isLong hA hC hw hm hmode hline hinc

end Favard
