import Favard.BalancedHistory

/-! Counting all bounded-run prefixes simultaneously, independently of the tail threshold. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard.BalancedSchedule

/-- All ordered lists of a fixed number of pieces, allowing zero lengths for padding. -/
abbrev PieceCodes (alphabet depth pieces : ℕ) :=
  Fin pieces → Fin alphabet × Fin (depth+2)

def decodePieces {alphabet depth pieces : ℕ} (symbol : Fin alphabet → ℤ)
    (code : PieceCodes alphabet depth pieces) : List ℤ :=
  (List.ofFn code).flatMap fun x => List.replicate x.2.val (symbol x.1)

/-- A union over all bounded-run codes has polynomial measure, with no
parameter-dependent enumeration of run lengths. -/
theorem pieceCode_exception {alphabet depth pieces : ℕ} (μ : Measure ℝ) [IsFiniteMeasure μ]
    {C w : ℝ} (hC : 0 ≤ C) (bad : PieceCodes alphabet depth pieces → Set ℝ)
    (hbad : ∀ c, μ.real (bad c) ≤ C*Real.exp (-w)) :
    μ.real (⋃ c, bad c) ≤ C*(2*(alphabet:ℝ))^pieces*((depth:ℝ)+1)^pieces*Real.exp (-w) := by
  have hcard : (Fintype.card (PieceCodes alphabet depth pieces):ℝ) =
      ((alphabet:ℝ)*((depth:ℝ)+2))^pieces := by
    simp [PieceCodes]
  have hdepth : (depth:ℝ)+2 ≤ 2*((depth:ℝ)+1) := by linarith [Nat.cast_nonneg (α:=ℝ) depth]
  have h := (measureReal_iUnion_fintype_le bad).trans (sum_le_sum fun c _ => hbad c)
  simp only [sum_const,Finset.card_univ,nsmul_eq_mul,hcard] at h
  apply h.trans
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (alphabet:ℝ)*((depth:ℝ)+2))
    (mul_le_mul_of_nonneg_left hdepth (Nat.cast_nonneg _)) pieces
  have hh := mul_le_mul_of_nonneg_right hpow (mul_nonneg hC (Real.exp_pos (-w)).le)
  apply hh.trans_eq
  rw [←mul_assoc (alphabet:ℝ) 2, mul_comm (alphabet:ℝ) 2, mul_pow]
  ring

end Favard.BalancedSchedule
