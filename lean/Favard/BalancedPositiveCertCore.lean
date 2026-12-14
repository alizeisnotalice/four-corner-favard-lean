import Favard.BalancedPositiveCertData
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

/-! Turning the positive-half integer tests into signed interval inequalities. -/
namespace Favard.BalancedPositiveCert

theorem le_maxAt (f : ℤ → ℕ) (a : ℤ) {j n : ℕ} (h : j ≤ n) :
    f (a+j) ≤ maxAt f a n := by
  induction n with
  | zero =>
    have hj : j=0 := by omega
    subst j
    simp [maxAt]
  | succ n ih =>
    rcases lt_or_eq_of_le h with h | rfl
    · exact (ih (by omega)).trans (le_max_right _ _)
    · exact le_max_left _ _

private theorem maxAt_attained (f : ℤ → ℕ) (a : ℤ) (n : ℕ) :
    ∃ j : ℕ, j ≤ n ∧ maxAt f a n = f (a+j) := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simp [maxAt]⟩
  | succ n ih =>
    rw [maxAt]
    rcases le_total (f (a+(n+1:ℕ))) (maxAt f a n) with h | h
    · obtain ⟨j,hj,hj'⟩ := ih
      exact ⟨j, hj.trans (Nat.le_succ _), (max_eq_right h).trans hj'⟩
    · exact ⟨n+1, le_rfl, max_eq_left h⟩

private theorem maxAt_reflect (f : ℤ → ℕ) (c a b : ℤ) (n : ℕ)
    (hab : a+b+n=c) (hf : ∀ j, f (c-j) = f j) : maxAt f a n = maxAt f b n := by
  have h (a b : ℤ) (hab : a+b+n=c) : maxAt f a n ≤ maxAt f b n := by
    obtain ⟨j,hj,hj'⟩ := maxAt_attained f a n
    have hindex : b+((n-j:ℕ):ℤ) = c-(a+j) := by omega
    simpa only [hindex,hf,hj'] using le_maxAt f b (Nat.sub_le n j)
  exact le_antisymm (h a b hab) (h b a (by omega))

theorem interval_le_maxAt (f : ℤ → ℕ) {a b j : ℤ} (ha : a ≤ j) (hb : j ≤ b) :
    f j ≤ maxAt f a (b-a).toNat := by
  have h : (j-a).toNat ≤ (b-a).toNat := by omega
  simpa only [show a+((j-a).toNat:ℤ)=j by omega] using le_maxAt f a h

def flip (d : Digit) : Digit := (d.1.rev,d.2.rev)

private theorem lower_flip (d : Digit) : lower (flip d) = -upper d := by
  rcases d with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> decide

private theorem upper_flip (d : Digit) : upper (flip d) = -lower d := by
  rcases d with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> decide

private theorem prob_flip (p : ProbBounds) (d : Digit) : p.at (flip d) = p.at d := by
  rcases d with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> rfl

private theorem sum9_flip (f : Digit → ℕ) : sum9 (fun d => f (flip d)) = sum9 f := by
  simp only [sum9,flip]
  change f (2,2)+f (2,1)+f (2,0)+f (1,2)+f (1,1)+f (1,0)+f (0,2)+f (0,1)+f (0,0) = _
  ac_rfl

theorem lower_le_upper (d : Digit) : lower d ≤ upper d :=
  (min_le_left _ _).trans (le_max_left _ _)

theorem Envelope.knot_even (r : Envelope) (e : ℤ) : r.knot (-e) = r.knot e := by
  simp only [Envelope.knot, Int.natAbs_neg]

private theorem vertexSum_even (r : Envelope) (e : ℤ) : r.vertexSum (-e) = r.vertexSum e := by
  unfold Envelope.vertexSum
  congr 1
  rw [← sum9_flip (fun d => r.p.at d *
    maxAt (fun v => r.knot (4*v)) (-e+lower d) (upper d-lower d).toNat)]
  congr 1
  funext d
  simp only [prob_flip,lower_flip,upper_flip,neg_sub_neg]
  congr 1
  apply maxAt_reflect _ 0
  · have h := lower_le_upper d
    omega
  · intro j
    simpa only [zero_sub,mul_neg] using r.knot_even (4*j)

theorem edgeIndex_flip (e : ℤ) : edgeIndex (-1-e) = edgeIndex e := by
  unfold edgeIndex
  split <;> split <;> omega

theorem Envelope.ratio_flip (r : Envelope) (e : ℤ) : r.ratio (-1-e) = r.ratio e :=
  congrArg (table r.ratioTable) (edgeIndex_flip e)

theorem Witness.weight_flip (r : Witness) (e : ℤ) : r.weight (-1-e) = r.weight e := by
  simp only [Witness.weight,edgeIndex_flip]

private theorem coeff_flip (r : Witness) (e : ℤ) : r.coeff (-1-e) = r.coeff e := by
  simp only [Witness.coeff,Envelope.ratio_flip,
    show (-1-e)/4 = -1-e/4 by omega, Witness.weight_flip]

private theorem adjSum_flip (r : Witness) (j : ℤ) : r.adjSum (-1-j) = r.adjSum j := by
  unfold Witness.adjSum
  rw [← sum9_flip (fun d => r.env.p.at d *
    maxAt r.coeff (-1-j-upper d) (upper d-lower d).toNat)]
  congr 1
  funext d
  simp only [prob_flip,lower_flip,upper_flip,neg_sub_neg]
  congr 1
  apply maxAt_reflect _ (-1)
  · have h := lower_le_upper d
    omega
  · exact coeff_flip r

theorem Checks.signedRatio {r : Witness} (h : Checks r) {e : ℤ}
    (he₀ : -4*(R:ℤ) ≤ e) (he₁ : e < 4*(R:ℤ)) :
    r.env.vertexSum e ≤ r.env.ratio e * r.env.knot e ∧
    r.env.vertexSum (e+1) ≤ r.env.ratio e * r.env.knot (e+1) := by
  have positive (k : ℕ) (hk : k < 4*R) :
      r.env.vertexSum k ≤ r.env.ratio k * r.env.knot k ∧
      r.env.vertexSum ((k:ℤ)+1) ≤ r.env.ratio k * r.env.knot ((k:ℤ)+1) :=
    of_decide_eq_true (checkRange_at h.ratio (Nat.zero_le k) (by simpa using hk))
  by_cases hn : 0 ≤ e
  · have hk : e.toNat < 4*R := by omega
    simpa only [Int.toNat_of_nonneg hn] using positive e.toNat hk
  · let k := -1-e
    have hk : 0 ≤ k := by dsimp [k]; omega
    have hk' : k.toNat < 4*R := by dsimp [k]; omega
    have h' := positive k.toNat hk'
    rw [Int.toNat_of_nonneg hk] at h'
    have he : k+1 = -e := by dsimp [k]; omega
    have he' : k = -(e+1) := by dsimp [k]; omega
    have hq : r.env.ratio k = r.env.ratio e := r.env.ratio_flip e
    rw [hq] at h'
    constructor
    · simpa only [he,vertexSum_even,Envelope.knot_even] using h'.2
    · simpa only [he',vertexSum_even,Envelope.knot_even] using h'.1

theorem Checks.signedAdj {r : Witness} (h : Checks r) {j : ℤ} (hj₀ : -(R:ℤ) ≤ j) (hj₁ : j < R) :
    0 < r.weight j ∧ r.adjSum j ≤ r.rho*(unit^r.exponent*r.weight j) := by
  have positive (k : ℕ) (hk : k < R) :
      0 < r.weight k ∧ r.adjSum k ≤ r.rho*(unit^r.exponent*r.weight k) :=
    of_decide_eq_true (checkRange_at h.adj (Nat.zero_le k) (by simpa using hk))
  by_cases hn : 0 ≤ j
  · have hj : j.toNat < R := by omega
    simpa only [Int.toNat_of_nonneg hn] using positive j.toNat hj
  · have hj : 0 ≤ -1-j := by omega
    have hj' : (-1-j).toNat < R := by omega
    simpa only [Int.toNat_of_nonneg hj,Witness.weight_flip,adjSum_flip] using positive (-1-j).toNat hj'

end Favard.BalancedPositiveCert
