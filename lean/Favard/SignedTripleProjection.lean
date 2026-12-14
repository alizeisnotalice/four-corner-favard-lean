import Favard.SignedTripleChart
import Favard.SignedTripleWindow
import Mathlib.Logic.Equiv.Fin.Basic

/-! The uniform signed bit-pair law is a translate of the native projected
word-start law. Labels are preserved even when projections coincide. -/
noncomputable section
open Set Finset
open scoped Classical BigOperators
namespace Favard.TripleGeometry

private def pairCons (n : ℕ) : (Bit × Bit) × (Bits n × Bits n) ≃ Bits (n+1) × Bits (n+1) where
  toFun p := (List.Vector.cons p.1.1 p.2.1,List.Vector.cons p.1.2 p.2.2)
  invFun p := ((p.1.head,p.2.head),(p.1.tail,p.2.tail))
  left_inv p := by simp [List.Vector.head_cons,List.Vector.tail_cons]
  right_inv p := Prod.ext (List.Vector.cons_head_tail p.1) (List.Vector.cons_head_tail p.2)

def bitPairLabel : (n : ℕ) → (Bits n × Bits n) ≃ Fin (4^n)
  | 0 => Fintype.equivOfCardEq (by simp [Bits,Bit,card_vector])
  | n+1 => (pairCons n).symm.trans
      ((Equiv.prodCongr finProdFinEquiv (bitPairLabel n)).trans
        (finProdFinEquiv.trans (finCongr (by rw [pow_succ,Nat.mul_comm]))))

private theorem bitPairLabel_cons (n : ℕ) (p : (Bit × Bit) × (Bits n × Bits n)) :
    (bitPairLabel (n+1) (pairCons n p)).val =
      (bitPairLabel n p.2).val + 4^n*(finProdFinEquiv p.1).val := by
  rw [bitPairLabel]
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.prodCongr_apply]
  rfl

private theorem projectionShift (a b : Bit) {z : ℝ} (hz : z < 1) :
    prefixShift (finProdFinEquiv (a,b)).val (z/(1-z)) =
      (1-z)*(3*(a.val:ℝ))+z*(3*(b.val:ℝ)) := by
  have hsub : (1:ℝ)-z ≠ 0 := by linarith only [hz]
  have hden : (1:ℝ)+z/(1-z) = 1/(1-z) := by
    field_simp [hsub]
    ring
  have hshift : normShift (z/(1-z)) = 3*z := by
    unfold normShift
    rw [hden]
    field_simp [hsub]
  fin_cases a <;> fin_cases b <;> norm_num [prefixShift,finProdFinEquiv,hshift] <;> ring

theorem bitPairLabel_start (n : ℕ) {z : ℝ} (hz : z < 1) (p : Bits n × Bits n) :
    prefixStart n (bitPairLabel n p).val (z/(1-z)) =
      (1-z)*bitValue p.1.val + z*bitValue p.2.val := by
  induction n with
  | zero =>
    have h (b : Bits 0) : b.val = [] := List.length_eq_zero_iff.mp b.property
    simp [prefixStart,h,bitValue]
  | succ n ih =>
    obtain ⟨p,rfl⟩ := (pairCons n).surjective p
    have hM : 0 < (4:ℕ)^n := by positivity
    have hidx := (bitPairLabel n p.2).isLt
    rw [bitPairLabel_cons]
    simp only [prefixStart,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hidx,
      Nat.add_mul_div_left _ _ hM,Nat.div_eq_of_lt hidx,zero_add]
    rw [ih,projectionShift _ _ hz]
    change ((1-z)*bitValue p.2.1.val+z*bitValue p.2.2.val+
      ((1-z)*(3*(p.1.1.val:ℝ))+z*(3*(p.1.2.val:ℝ))))/4 =
      (1-z)*((3*(p.1.1.val:ℝ)+bitValue p.2.1.val)/4) +
        z*((3*(p.1.2.val:ℝ)+bitValue p.2.2.val)/4)
    ring

private def reflectBits {n : ℕ} (p : Bits n) : Bits n :=
  ⟨p.val.map complementBit, by rw [List.length_map,p.property]⟩

private theorem reflectBits_involutive (n : ℕ) : Function.Involutive (@reflectBits n) := by
  intro p
  apply Subtype.ext
  have h : complementBit ∘ complementBit = id := by
    funext b
    fin_cases b <;> decide
  simp only [reflectBits,List.map_map,h,List.map_id]

def signedBitPairLabel (n : ℕ) : (Bits n × Bits n) ≃ Fin (4^n) :=
  (Equiv.prodCongr (Equiv.refl _)
    ⟨reflectBits,reflectBits,reflectBits_involutive n,reflectBits_involutive n⟩).trans (bitPairLabel n)

theorem signedBitPairLabel_start (n : ℕ) {z : ℝ} (hz : z < 1) (p : Bits n × Bits n) :
    mixed z (bitValue p.1.val) (bitValue p.2.val) =
      prefixStart n (signedBitPairLabel n p).val (z/(1-z))-z*(1-kernelScale n) := by
  unfold signedBitPairLabel
  simp only [Equiv.trans_apply,Equiv.prodCongr_apply]
  rw [bitPairLabel_start n hz]
  have hr := bitValue_reflection p.2.val
  rw [p.2.property] at hr
  change mixed z (bitValue p.1.val) (bitValue p.2.val) =
    (1-z)*bitValue p.1.val+z*bitValue (p.2.val.map complementBit)-z*(1-kernelScale n)
  rw [hr]
  unfold mixed
  ring

end Favard.TripleGeometry

namespace Favard.TripleGeometry

theorem signedBitWindow_mass (m : ℕ) {z c w M : ℝ} (hz₁ : 1/3 ≤ z) (hz₂ : z ≤ 1/2)
    (hw : 0 ≤ w) (hM : ∀ x, Z m (z/(1-z)) x ≤ M) :
    (𝔼 p : Bits m × Bits m, (if |mixed z (bitValue p.1.val) (bitValue p.2.val)-c| ≤ w
      then 1 else 0 : ℝ)) ≤ (2*w+kernelScale m)*M := by
  let q := c+z*(1-kernelScale m)-w
  let t := z/(1-z)
  have hz : z < 1 := by linarith only [hz₂]
  have ht₁ : 1/2 ≤ t := by
    dsimp [t]
    apply (le_div_iff₀ (by linarith only [hz] : 0<1-z)).2
    linarith only [hz₁]
  have ht₂ : t ≤ 1 := by
    dsimp [t]
    apply (div_le_iff₀ (by linarith only [hz] : 0<1-z)).2
    linarith only [hz₂]
  let test := fun i : ℕ => if prefixStart m i t ∈ Icc q (q+2*w) then (1:ℝ) else 0
  have he := Fintype.expect_equiv (signedBitPairLabel m)
    (fun p : Bits m × Bits m => if |mixed z (bitValue p.1.val) (bitValue p.2.val)-c| ≤ w
      then (1:ℝ) else 0) (fun i => test i.val) (fun p => by
      change (if |mixed z (bitValue p.1.val) (bitValue p.2.val)-c| ≤ w then 1 else 0) = _
      rw [signedBitPairLabel_start m hz]
      unfold test q t
      congr 1
      simp only [abs_le,Set.mem_Icc]
      apply propext
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂])
  rw [he,Fintype.expect_eq_sum_div_card, Fintype.card_fin,Fin.sum_univ_eq_sum_range]
  have hsum : (∑ i ∈ Finset.range (4^m), test i) = (signedStartWindow m t q (2*w)).card := by
    unfold test signedStartWindow
    rw [Finset.natCast_card_filter]
  rw [hsum]
  push_cast
  have h := signedStartWindow_mass m ht₁ ht₂ (show 0 ≤ 2*w by positivity) hM (q := q)
  simpa [kernelScale,div_pow,one_div] using h

end Favard.TripleGeometry
