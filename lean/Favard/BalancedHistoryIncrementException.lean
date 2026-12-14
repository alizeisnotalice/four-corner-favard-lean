import Favard.BalancedHistoryLayers
import Favard.BalancedHistoryTransfer
import Favard.BalancedHistoryWordCount
import Favard.RelativeSpatialSlope

/-! Reblocking of the angular square estimate and its simultaneous Chebyshev exception. -/
noncomputable section
open Set MeasureTheory Finset
namespace Favard.BalancedSchedule

def historyIncrement (P : List ℤ) (h : ℤ) (k : ℕ) (t : ℝ) : ℝ :=
  historyR P h (k+1) t - historyR P h k t

private theorem continuous_tilt_run_tent (P : List ℤ) :
    Continuous (fun u : ℝ × ℝ => run u.1 P tent u.2) := by
  induction P with
  | nil =>
    change Continuous (fun u : ℝ × ℝ => tent u.2)
    unfold tent
    fun_prop
  | cons h P ih =>
    simp only [run, tiltTransfer]
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    apply continuous_const.mul
    change Continuous ((fun u : ℝ × ℝ => run u.1 P tent u.2) ∘
      (fun u : ℝ × ℝ => (u.1, 4*u.2+tiltShift u.1 i j)))
    apply ih.comp
    unfold tiltShift
    fun_prop

theorem historyD_continuousOn (P : List ℤ) {a b : ℝ} (ha : 1/2 < a) :
    ContinuousOn (historyD P) (Icc a b) := by
  have hs : ContinuousOn normShift (Icc a b) := by
    unfold normShift
    have hden (t : ℝ) (ht : t ∈ Icc a b) : (1:ℝ)+t ≠ 0 := ne_of_gt (by linarith [ht.1])
    exact (continuous_const.mul continuous_id).continuousOn.div (continuous_const.add continuous_id).continuousOn hden
  apply continuousOn_const.mul
  exact (continuous_tilt_run_tent P).comp_continuousOn
    (hs.prodMk ((continuousOn_const.sub hs).sub hs))

theorem historyIncrement_continuousOn (P : List ℤ) (h : ℤ) (k : ℕ) {a b : ℝ}
    (ha : 1/2 < a) (hb : b ≤ 1) : ContinuousOn (historyIncrement P h k) (Icc a b) := by
  have hR (l : ℕ) : ContinuousOn (historyR P h l) (Icc a b) :=
    (historyD_continuousOn _ ha).div (historyD_continuousOn P ha) (fun t ht =>
      (historyD_pos P (ha.trans_le ht.1) (ht.2.trans hb)).ne')
  exact (hR _).sub (hR _)

private theorem historyIncrement_integrable (P : List ℤ) (h : ℤ) (k : ℕ) {a b : ℝ}
    (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntegrableOn (fun t => |historyIncrement P h k t|^2) (Ioc a b) :=
  (((historyIncrement_continuousOn P h k ha hb).abs.pow 2).intervalIntegrable_of_Icc hab).1

/-- This short relative-square estimate is unconditional for the original law. -/
theorem historyIncrement_original_short_square {a b : ℝ} (ha : 1/2 < a)
    (hab : a < b) (hb : b ≤ 1) : ∃ C : ℝ, 0 < C ∧ ∀ m k : ℕ, k ≤ m →
    (∫ t in Ioc a b, |historyIncrement (List.replicate m 192) 192 k t|^2) ≤
      C*(9/16:ℝ)^k := by
  obtain ⟨C,hC,h⟩ := exists_relative_square_increment_bound ha hab hb
  refine ⟨C,hC,fun m k hk => ?_⟩
  rw [← integral_Icc_eq_integral_Ioc]
  apply le_trans _ (h m k hk)
  apply le_of_eq
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have ht₀ : 1/2 ≤ t := ha.le.trans ht.1
  have ht₁ : t ≤ 1 := ht.2.trans hb
  have h₀ := historyR_original (m:=m) (n:=m+k) (by omega) ht₀ ht₁
  have h₁ := historyR_original (m:=m) (n:=m+k+1) (by omega) ht₀ ht₁
  rw [show m+k-m = k by omega] at h₀
  rw [show m+k+1-m = k+1 by omega] at h₁
  simp only [historyIncrement,h₀,h₁,sub_div]

theorem historyIncrement_reblock (P : List ℤ) (h : ℤ) (v l : ℕ) {t : ℝ}
    (ht : 1/2 < t) (hu : t ≤ 1) :
    historyIncrement P h (v+l) t = historyR P h v t *
      historyIncrement (P++List.replicate v h) h l t := by
  simp only [historyIncrement,Nat.add_assoc,historyR_add P h v _ ht hu,mul_sub]

def historyIncrementExponent (d ν : ℝ) (m k : ℕ) : ℝ :=
  if k ≤ m then -d*k else -((d+ν)*m+(d-ν)*k)/2

/-- The midpoint split in (7). The rounded half-step costs a single factor
`exp (d+ν)` in the square estimate. -/
theorem historyIncrement_long_square {P : List ℤ} {h : ℤ} {k : ℕ}
    (hk : P.length < k) {a b d ν A C : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hdν : 0 ≤ d+ν)
    (hupper : ∀ v t, t ∈ Ioc a b → historyR P h v t ≤ A*Real.exp (ν*v))
    (hshort : ∀ Q : List ℤ, ∀ l ≤ Q.length,
      (∫ t in Ioc a b, |historyIncrement Q h l t|^2) ≤ C*Real.exp (-2*d*l)) :
    (∫ t in Ioc a b, |historyIncrement P h k t|^2) ≤
      (A^2*C*Real.exp (d+ν))*Real.exp (2*historyIncrementExponent d ν P.length k) := by
  let v := (k-P.length+1)/2
  let l := k-v
  let Q := P++List.replicate v h
  have hsplit : v+l = k := by dsimp [l,v]; omega
  have hl : l ≤ Q.length := by simp [Q]; dsimp [l,v]; omega
  have hv : (2:ℝ)*(v:ℝ) ≤ (k:ℝ)-(P.length:ℝ)+1 := by
    have hh : 2*v+P.length ≤ k+1 := by dsimp [v]; omega
    have hh' : (2:ℝ)*(v:ℝ)+(P.length:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast hh
    linarith only [hh']
  have hs : (v:ℝ)+(l:ℝ) = k := by exact_mod_cast hsplit
  have hExp : 2*(ν*v)-2*d*l ≤ d+ν+2*historyIncrementExponent d ν P.length k := by
    rw [historyIncrementExponent,ite_eq_right (not_le.mpr hk), show (l:ℝ) = (k:ℝ)-v by linarith only [hs]]
    nlinarith only [mul_le_mul_of_nonneg_left hv hdν]
  calc
    _ ≤ ∫ t in Ioc a b, (A*Real.exp (ν*v))^2*|historyIncrement Q h l t|^2 := by
      apply setIntegral_mono_on (historyIncrement_integrable _ _ _ ha hab hb)
        ((historyIncrement_integrable _ _ _ ha hab hb).const_mul _) measurableSet_Ioc
      intro t ht
      have hpos := historyR_pos P h v (ha.trans ht.1) (ht.2.trans hb)
      rw [← hsplit,historyIncrement_reblock P h v l (ha.trans ht.1) (ht.2.trans hb),
        abs_mul,mul_pow,abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos.le (hupper v t ht) 2) (sq_nonneg _)
    _ ≤ (A*Real.exp (ν*v))^2*(C*Real.exp (-2*d*l)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hshort Q l hl) (sq_nonneg _)
    _ = (A^2*C)*Real.exp (2*(ν*v)-2*d*l) := by
      rw [mul_pow,← Real.exp_nat_mul, show 2*(ν*(v:ℝ))-2*d*l = 2*(ν*v)+(-2*d*l) by ring,
        Real.exp_add]
      ring
    _ ≤ _ := by
      rw [mul_assoc (A^2*C),← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity)

/-- Chebyshev with the delayed-square envelope. The normalized threshold uses
the same exponent as the balanced short and long cutoff. -/
theorem historyIncrement_chebyshev {a b d ν C w : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (P : List ℤ) (h : ℤ) (k : ℕ)
    (hM : (∫ t in Ioc a b, |historyIncrement P h k t|^2) ≤
      C*Real.exp (2*historyIncrementExponent d ν P.length k)) :
    (volume.restrict (Ioc a b)).real
      {t | Real.exp (w/2+historyIncrementExponent d ν P.length k) < |historyIncrement P h k t|} ≤
      C*Real.exp (-w) := by
  let e := historyIncrementExponent d ν P.length k
  have h := balancedHistory_conditional_markov (s:=0) (w:=w) (v:=e) (b:=1) (r:=2)
    (by norm_num) (fun _ => abs_nonneg _) (historyIncrement_integrable P h k ha hab hb) (P:=C) (by
      convert hM using 2 <;> dsimp [e] <;> ring)
  simpa [e] using h

/-- A single exceptional set works for the bounded-run lists needed by the
induction. Appending one code records the law and trial length, so the
polynomial degree is the number of pieces plus one. -/
theorem historyIncrement_simultaneous_exception {a b : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    {alphabet pieces n : ℕ} (symbol : Fin alphabet → ℤ)
    (d ν : ℤ → ℝ) (longLaw : ℤ → Prop) {C w : ℝ} (hC : 0 ≤ C)
    (hM : ∀ (c : PieceCodes alphabet n pieces) (j : Fin alphabet) (k : Fin (n+2)),
      let P := decodePieces symbol c
      let h := symbol j
      P.length+k.val+1 ≤ n → (k.val ≤ P.length ∨ longLaw h) →
      (∫ t in Ioc a b, |historyIncrement P h k.val t|^2) ≤
        C*Real.exp (2*historyIncrementExponent (d h) (ν h) P.length k.val)) :
    ∃ bad : Set ℝ, (volume.restrict (Ioc a b)).real bad ≤
        C*(2*(alphabet:ℝ))^(pieces+1)*((n:ℝ)+1)^(pieces+1)*Real.exp (-w) ∧
      ∀ (c : PieceCodes alphabet n pieces) (j : Fin alphabet) (k : Fin (n+2)),
      let P := decodePieces symbol c
      let h := symbol j
      P.length+k.val+1 ≤ n → (k.val ≤ P.length ∨ longLaw h) →
      ∀ t ∉ bad, |historyIncrement P h k.val t| ≤
        Real.exp (w/2+historyIncrementExponent (d h) (ν h) P.length k.val) := by
  classical
  let μ := volume.restrict (Ioc a b)
  let B (c : PieceCodes alphabet n (pieces+1)) : Set ℝ :=
    let P := decodePieces symbol (fun i => c i.succ)
    let h := symbol (c 0).1
    let k := (c 0).2.val
    if P.length+k+1 ≤ n ∧ (k ≤ P.length ∨ longLaw h) then
      {t | Real.exp (w/2+historyIncrementExponent (d h) (ν h) P.length k) < |historyIncrement P h k t|}
    else ∅
  refine ⟨⋃ c, B c, pieceCode_exception μ hC B (fun c => ?_), ?_⟩
  · dsimp only [B]
    split
    · rename_i hh
      exact historyIncrement_chebyshev ha hab hb _ _ _ (w:=w)
        (hM (fun i => c i.succ) (c 0).1 (c 0).2 hh.1 hh.2)
    · simpa only [measureReal_empty] using mul_nonneg hC (Real.exp_pos (-w)).le
  · intro c j k P h hlen hlegal t hnot
    let c' : PieceCodes alphabet n (pieces+1) := Fin.cons (j,k) c
    have hc' : ∀ i : Fin pieces, c' i.succ = c i := fun i => Fin.cons_succ _ _ _
    have h0 : c' 0 = (j,k) := Fin.cons_zero _ _
    apply le_of_not_gt
    intro hbad
    apply hnot
    refine mem_iUnion.mpr ⟨c', ?_⟩
    have hh : P.length+k.val+1 ≤ n ∧ (k.val ≤ P.length ∨ longLaw h) := ⟨hlen,hlegal⟩
    simpa only [B,h0,show (fun i => c' i.succ) = c from funext hc',P,h,
      ite_eq_left hh,mem_ofPred_eq] using hbad

end Favard.BalancedSchedule
