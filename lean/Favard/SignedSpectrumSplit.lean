import Favard.SignedSpectrumLaw

/-! The finite digit measure of a pattern splits exactly into the revealed
prefix law and the independent three-pair law used in the frozen estimate. -/
noncomputable section
open Finset Set
namespace Favard.TripleGeometry

theorem signedTailScale (m b : ℕ) : kernelScale (m+b) = kernelScale m/(4:ℝ)^b := by
  simp only [kernelScale,pow_add,div_eq_mul_inv,one_mul,inv_pow]

theorem signedFreeze_scale (s : ℕ) :
    kernelScale (3*s/4) ≤ 64*((4:ℝ)^(s-3*s/4))^(-3:ℝ) := by
  let m := 3*s/4
  let b := s-m
  have hn : 3*b ≤ m+3 := by dsimp [m,b]; omega
  have hr : (3:ℝ)*(b:ℝ) ≤ (m:ℝ)+3 := by exact_mod_cast hn
  have hbase : 0 < (4:ℝ) := by norm_num
  change kernelScale m ≤ 64*((4:ℝ)^b)^(-3:ℝ)
  calc
    kernelScale m = (4:ℝ)^(-(m:ℝ)) := by
      rw [Real.rpow_neg hbase.le, Real.rpow_natCast]
      simp [kernelScale,one_div,inv_pow]
    _ ≤ (4:ℝ)^(3+(b:ℝ)*(-3)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 64*((4:ℝ)^b)^(-3:ℝ) := by
      rw [Real.rpow_add hbase, Real.rpow_natCast_mul hbase.le,
        show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      norm_num

abbrev SignedFrozenPrefix (j m : ℕ) :=
  (SignedTailPair j × SignedTailPair m) × SignedTailPair m × SignedTailPair m

def signedPrefixAxisX {j m : ℕ} (p : SignedFrozenPrefix j m) : Axis :=
  ⟨bitValue p.1.1.1.val, bitValue p.1.2.1.val, bitValue p.2.1.1.val, bitValue p.2.2.1.val⟩

def signedPrefixAxisY {j m : ℕ} (p : SignedFrozenPrefix j m) : Axis :=
  ⟨bitValue p.1.1.2.val, bitValue p.1.2.2.val, bitValue p.2.1.2.val, bitValue p.2.2.2.val⟩

private theorem bitValue_unit {n : ℕ} (v : Bits n) : bitValue v.val ∈ Icc (0:ℝ) 1 := by
  obtain ⟨h₀,h₁⟩ := bitValue_bounds v.val
  exact ⟨h₀,h₁.trans (sub_le_self _ (kernelScale_pos _).le)⟩

private theorem signedRevealedP_bounds {j : ℕ} (v : Bits j) :
    bitValue v.val ∈ Icc 0 (1-4*kernelScale (j+1)) := by
  have h := bitValue_bounds v.val
  rw [v.property] at h
  rw [kernelScale_succ]
  exact ⟨h.1,by linarith [h.2]⟩

theorem signedPrefixAxis_admissible {j m : ℕ} (p : SignedFrozenPrefix j m) :
    (signedPrefixAxisX p).Admissible (kernelScale (j+1)) ∧
    (signedPrefixAxisY p).Admissible (kernelScale (j+1)) :=
  ⟨⟨signedRevealedP_bounds _,bitValue_unit _,bitValue_unit _,bitValue_unit _⟩,
    ⟨signedRevealedP_bounds _,bitValue_unit _,bitValue_unit _,bitValue_unit _⟩⟩

theorem signedTail_unit {i j k : ℕ} (t : SignedTailSample i j k) :
    (signedTailX t).Unit ∧ (signedTailY t).Unit :=
  ⟨⟨bitValue_unit _,bitValue_unit _,bitValue_unit _⟩,
    ⟨bitValue_unit _,bitValue_unit _,bitValue_unit _⟩⟩

private def appendBits {m b n : ℕ} (h : m+b=n) (p : Bits m) (t : Bits b) : Bits n :=
  ⟨p.val ++ t.val, by rw [List.length_append,p.property,t.property,h]⟩

private def leftBits {m n : ℕ} (h : m ≤ n) (w : Bits n) : Bits m :=
  ⟨w.val.take m, by rw [List.length_take,w.property,Nat.min_eq_left h]⟩

private def rightBits {m b n : ℕ} (h : m+b=n) (w : Bits n) : Bits b :=
  ⟨w.val.drop m, by rw [List.length_drop,w.property,← h]; omega⟩

private theorem leftBits_append {m b n : ℕ} (h : m+b=n) (p : Bits m) (t : Bits b) :
    leftBits (show m ≤ n by omega) (appendBits h p t) = p := by
  apply Subtype.ext
  change (p.val ++ t.val).take m = p.val
  simpa only [p.property] using List.take_append_length (l₁ := p.val) (l₂ := t.val)

private theorem rightBits_append {m b n : ℕ} (h : m+b=n) (p : Bits m) (t : Bits b) :
    rightBits h (appendBits h p t) = t := by
  apply Subtype.ext
  change (p.val ++ t.val).drop m = t.val
  simpa only [p.property] using List.drop_append_length (l₁ := p.val) (l₂ := t.val)

private theorem append_left_right {m b n : ℕ} (h : m+b=n) (w : Bits n) :
    appendBits h (leftBits (show m ≤ n by omega) w) (rightBits h w) = w := by
  apply Subtype.ext
  exact List.take_append_drop _ _

private theorem bitValue_appendBits {m b n : ℕ} (h : m+b=n) (p : Bits m) (t : Bits b) :
    bitValue (appendBits h p t).val = bitValue p.val + kernelScale m * bitValue t.val := by
  change bitValue (p.val ++ t.val) = _
  rw [bitValue_append,p.property]

private def signedJoin {j m b : ℕ}
    (p : SignedFrozenPrefix j m) (t : SignedTailSample b b (j+1+b)) : Pattern j (m+b) :=
  (⟨p.1.1.1,appendBits rfl p.1.2.1 t.2.1.1,appendBits rfl p.2.1.1 t.1.1,
    appendBits (m := m) (b := j+1+b) (n := j+1+(m+b)) (by omega) p.2.2.1 t.2.2.1⟩,
   ⟨p.1.1.2,appendBits rfl p.1.2.2 t.2.1.2,appendBits rfl p.2.1.2 t.1.2,
    appendBits (m := m) (b := j+1+b) (n := j+1+(m+b)) (by omega) p.2.2.2 t.2.2.2⟩)

private def signedSplit {j m b : ℕ} (w : Pattern j (m+b)) :
    SignedFrozenPrefix j m × SignedTailSample b b (j+1+b) :=
  (⟨⟨⟨w.1.1,w.2.1⟩,⟨leftBits (by omega) w.1.2.1,leftBits (by omega) w.2.2.1⟩⟩,
      ⟨leftBits (by omega) w.1.2.2.1,leftBits (by omega) w.2.2.2.1⟩,
      ⟨leftBits (m := m) (n := j+1+(m+b)) (by omega) w.1.2.2.2,leftBits (m := m) (n := j+1+(m+b)) (by omega) w.2.2.2.2⟩⟩,
   ⟨⟨rightBits rfl w.1.2.2.1,rightBits rfl w.2.2.2.1⟩,
      ⟨rightBits rfl w.1.2.1,rightBits rfl w.2.2.1⟩,
      ⟨rightBits (m := m) (b := j+1+b) (n := j+1+(m+b)) (by omega) w.1.2.2.2,rightBits (m := m) (b := j+1+b) (n := j+1+(m+b)) (by omega) w.2.2.2.2⟩⟩)

/-- Reveal P completely and only the first m digits in each U, V and W. -/
def signedPatternEquiv (j m b : ℕ) :
    (SignedFrozenPrefix j m × SignedTailSample b b (j+1+b)) ≃ Pattern j (m+b) where
  toFun pt := signedJoin pt.1 pt.2
  invFun := signedSplit
  left_inv pt := by
    rcases pt with ⟨⟨⟨⟨_,_⟩,⟨_,_⟩⟩,⟨_,_⟩,⟨_,_⟩⟩,⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩⟩
    simp only [signedJoin,signedSplit,leftBits_append,rightBits_append]
  right_inv w := by
    rcases w with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩
    simp only [signedJoin,signedSplit,append_left_right]

theorem signedPatternEquiv_axes {j m b : ℕ} (p : SignedFrozenPrefix j m) (t : SignedTailSample b b (j+1+b)) :
    digitAxis (signedPatternEquiv j m b (p,t)).1 = (signedPrefixAxisX p).append (kernelScale m) (signedTailX t) ∧
    digitAxis (signedPatternEquiv j m b (p,t)).2 = (signedPrefixAxisY p).append (kernelScale m) (signedTailY t) := by
  simp only [signedPatternEquiv, Equiv.coe_fn_mk,signedJoin,digitAxis,signedPrefixAxisX,signedPrefixAxisY,
    Axis.append,signedTailX,signedTailY,bitValue_appendBits,eq_self,and_self]

def signedPrefixWeight (j m : ℕ) : ℝ := (4:ℝ)⁻¹^(j+3*m)

theorem signedPrefixWeight_sum (j m : ℕ) :
    (∑ _p : SignedFrozenPrefix j m, signedPrefixWeight j m) = 1 := by
  have hcard : Fintype.card (SignedFrozenPrefix j m) = 4^(j+3*m) := by
    unfold SignedFrozenPrefix
    rw [Fintype.card_prod (SignedTailPair j × SignedTailPair m) (SignedTailPair m × SignedTailPair m),
      Fintype.card_prod (SignedTailPair j) (SignedTailPair m), Fintype.card_prod (SignedTailPair m) (SignedTailPair m)]
    simp only [signedTailPair_card, ← pow_add]
    congr 1
    omega
  simp only [sum_const,card_univ,hcard,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,signedPrefixWeight,inv_pow]
  exact mul_inv_cancel₀ (by positivity)

/-- Exact normalized counting, so every conditional tail is averaged with
its actual uniform probability even when the revealed common prefix is long. -/
theorem signedPattern_average (j m b : ℕ) (F : Pattern j (m+b) → ℝ) :
    (Fintype.card (Pattern j (m+b)) : ℝ)⁻¹ * ∑ w, F w =
      ∑ p : SignedFrozenPrefix j m, signedPrefixWeight j m *
        ∑ t : SignedTailSample b b (j+1+b), signedTailWeight b b (j+1+b) *
          F (signedPatternEquiv j m b (p,t)) := by
  let e := signedPatternEquiv j m b
  let W := signedPrefixWeight j m
  let C := signedTailWeight b b (j+1+b)
  let I := SignedFrozenPrefix j m × SignedTailSample b b (j+1+b)
  have hnorm : (∑ _pt : I, W*C) = 1 := by
    change (∑ _pt : SignedFrozenPrefix j m × SignedTailSample b b (j+1+b), W*C) = 1
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, show (∑ _t : SignedTailSample b b (j+1+b), C) = 1 from
      signedTailWeight_sum b b (j+1+b), mul_one]
    exact signedPrefixWeight_sum j m
  have hc : (Fintype.card (Pattern j (m+b)) : ℝ)*(W*C) = 1 := by
    rw [← Fintype.card_congr e]
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hnorm
  have hn : (Fintype.card (Pattern j (m+b)) : ℝ) ≠ 0 := by
    intro h
    rw [h,zero_mul] at hc
    norm_num at hc
  have he : (Fintype.card (Pattern j (m+b)) : ℝ)⁻¹ = W*C := by
    apply mul_left_cancel₀ hn
    rw [mul_inv_cancel₀ hn,hc]
  rw [he,← e.sum_comp F]
  change W*C*(∑ pt : I, F (e pt)) = ∑ p : SignedFrozenPrefix j m, W*(∑ t, C*F (e (p,t)))
  rw [Fintype.sum_prod_type (fun pt : SignedFrozenPrefix j m × SignedTailSample b b (j+1+b) => F (e pt)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  exact mul_assoc _ _ _

end Favard.TripleGeometry
