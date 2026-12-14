import Favard.DualRowsData
import Mathlib.Algebra.Order.Ring.Int
import Lean.Elab.Tactic.Omega

/-! Spatial reflection eliminates the second signed arithmetic pass. -/
namespace Favard.DualRows

theorem minAt_le_sample (v : ℤ → ℕ) (i : ℤ) {k n : ℕ} (hk : k ≤ n) :
    minAt v i n ≤ v (i+k) := by
  induction n with
  | zero => simp_all [minAt]
  | succ n ih =>
    rcases lt_or_eq_of_le hk with h|rfl
    · exact (min_le_right _ _).trans (ih (by omega))
    · exact min_le_left _ _

theorem le_maxAt_sample (v : ℤ → ℕ) (i : ℤ) {k n : ℕ} (hk : k ≤ n) :
    v (i+k) ≤ maxAt v i n := by
  induction n with
  | zero => simp_all [maxAt]
  | succ n ih =>
    rcases lt_or_eq_of_le hk with h|rfl
    · exact (ih (by omega)).trans (le_max_right _ _)
    · exact le_max_left _ _


theorem edgeAbs_reflect (e : ℤ) : edgeAbs (-e-1) = edgeAbs e := by
  unfold edgeAbs
  split <;> split <;> omega

theorem knot_reflect (r : Template) (e : ℤ) : knot r (-e) = knot r e := by
  simp [knot]

theorem numerator_reflect (r : Template) (e : ℤ) : numerator r (-e) = numerator r e := by
  by_cases he : e % 4 = 0
  · have hq : -e / 4 = -(e/4) := by omega
    have ht : -e % 4 = 0 := by omega
    simp [numerator, he, hq, ht, knot_reflect]
  · have hq : -e / 4 = -(e/4+1) := by omega
    have hq' : -e / 4 + 1 = -(e/4) := by omega
    have ht : (-e % 4).toNat = 4-(e%4).toNat := by omega
    have ht' : 4-(4-(e%4).toNat) = (e%4).toNat := by omega
    rw [numerator,numerator,ht,ht',hq',hq,knot_reflect,knot_reflect,Nat.add_comm]

theorem minAt_attained (v : ℤ → ℕ) (i : ℤ) (n : ℕ) :
    ∃ k : ℕ, k ≤ n ∧ minAt v i n = v (i+k) := by
  induction n with
  | zero => exact ⟨0, by omega, by simp [minAt]⟩
  | succ n ih =>
    rw [minAt]
    rcases le_total (v (i+(n+1:ℕ))) (minAt v i n) with h|h
    · exact ⟨n+1, Nat.le_refl _, min_eq_left h⟩
    · obtain ⟨k, hk, he⟩ := ih
      exact ⟨k, by omega, (min_eq_right h).trans he⟩

theorem maxAt_attained (v : ℤ → ℕ) (i : ℤ) (n : ℕ) :
    ∃ k : ℕ, k ≤ n ∧ maxAt v i n = v (i+k) := by
  induction n with
  | zero => exact ⟨0, by omega, by simp [maxAt]⟩
  | succ n ih =>
    rw [maxAt]
    rcases le_total (maxAt v i n) (v (i+(n+1:ℕ))) with h|h
    · exact ⟨n+1, Nat.le_refl _, max_eq_left h⟩
    · obtain ⟨k, hk, he⟩ := ih
      exact ⟨k, by omega, (max_eq_right h).trans he⟩

theorem minAt_reflect (v : ℤ → ℕ) (c i j : ℤ) (n : ℕ)
    (hij : i+j+n=c) (hv : ∀ e, v (c-e) = v e) : minAt v i n = minAt v j n := by
  have compare (a b : ℤ) (hab : a+b+n=c) : minAt v a n ≤ minAt v b n := by
    obtain ⟨k, hk, he⟩ := minAt_attained v b n
    have hsplit : a+((n-k:ℕ):ℤ)=c-(b+k) := by omega
    simpa only [he, hsplit,hv] using (minAt_le_sample v a (Nat.sub_le n k))
  exact le_antisymm (compare i j hij) (compare j i (by omega))

theorem maxAt_reflect (v : ℤ → ℕ) (c i j : ℤ) (n : ℕ)
    (hij : i+j+n=c) (hv : ∀ e, v (c-e) = v e) : maxAt v i n = maxAt v j n := by
  have compare (a b : ℤ) (hab : a+b+n=c) : maxAt v a n ≤ maxAt v b n := by
    obtain ⟨k, hk, he⟩ := maxAt_attained v a n
    have hsplit : b+((n-k:ℕ):ℤ)=c-(a+k) := by omega
    simpa only [he, hsplit,hv] using (le_maxAt_sample v b (Nat.sub_le n k))
  exact le_antisymm (compare i j hij) (compare j i (by omega))

private theorem lo_swap (r : Template) (d : Digit) : lo r d.swap = -(hi r d) := by
  have hd (U : ℕ) : delta r U d.swap = -delta r U d := by simp only [delta, Prod.swap]; omega
  simp only [lo,hi,hd]
  rcases le_total (delta r r.A d) (delta r r.B d) with h|h
  · rw [max_eq_right h, min_eq_right (by omega)]
  · rw [max_eq_left h, min_eq_left (by omega)]

private theorem hi_swap (r : Template) (d : Digit) : hi r d.swap = -(lo r d) := by
  have hd (U : ℕ) : delta r U d.swap = -delta r U d := by simp only [delta, Prod.swap]; omega
  simp only [lo,hi,hd]
  rcases le_total (delta r r.A d) (delta r r.B d) with h|h
  · rw [min_eq_left h, max_eq_left (by omega)]
  · rw [min_eq_right h, max_eq_right (by omega)]

private theorem lo_le_hi (r : Template) (d : Digit) : lo r d ≤ hi r d :=
  (min_le_left ..).trans (le_max_left ..)

theorem lower_reflect (r : Template) (e : ℤ) (d : Digit) : lower r (-e) d.swap = lower r e d := by
  have h := lo_le_hi r d
  unfold lower
  rw [lo_swap, hi_swap, show -(lo r d) - -(hi r d) = hi r d - lo r d by omega]
  apply minAt_reflect _ 0
  · omega
  · simpa using knot_reflect r

def coeffNat (r : Template) (e : ℤ) := cellWeight r (e/4) * ratio r e ^ 3

theorem cellWeight_reflect (r : Template) (i : ℤ) : cellWeight r (-i-1) = cellWeight r i := by
  simp only [cellWeight, edgeAbs_reflect]

theorem ratio_reflect (r : Template) (e : ℤ) : ratio r (-e-1) = ratio r e := by
  simp only [ratio, edgeAbs_reflect]

theorem coeffNat_reflect (r : Template) (e : ℤ) : coeffNat r (-e-1) = coeffNat r e := by
  simp only [coeffNat, ratio_reflect, show (-e-1)/4 = -(e/4)-1 by omega, cellWeight_reflect]

theorem upper_reflect (r : Template) (e : ℤ) (d : Digit) : upper r (-e-1) d.swap = upper r e d := by
  have h := lo_le_hi r d
  simp only [upper, lo_swap, hi_swap, show -(lo r d) - -(hi r d) = hi r d - lo r d by omega]
  apply maxAt_reflect _ (-1)
  · omega
  · intro k
    change coeffNat r (-1-k) = coeffNat r k
    rw [show -1-k = -k-1 by omega, coeffNat_reflect]

theorem sum16_swap (f : Digit → ℕ) : sum16 (fun d => f d.swap) = sum16 f := by
  simp only [sum16, Prod.swap]; ac_rfl

theorem ratioOK_reflect (r : Template) (e : ℤ) : ratioOK r (-e-1) = ratioOK r e := by
  have hs (e : ℤ) : sum16 (lower r (-e)) = sum16 (lower r e) := by
    rw [← sum16_swap (lower r (-e))]
    simp only [lower_reflect]
  rw [ratioOK, ratioOK, ratio_reflect, show -e-1=-(e+1) by omega,
    show -(e+1)+1 = -e by omega, numerator_reflect, numerator_reflect, hs, hs]
  simp only [Bool.decide_and, Bool.and_comm]

theorem dualOK_reflect (r : Template) (e : ℤ) : dualOK r (-e-1) = dualOK r e := by
  have hs : sum16 (upper r (-e-1)) = sum16 (upper r e) := by
    rw [← sum16_swap (upper r (-e-1))]
    simp only [upper_reflect]
  rw [dualOK, dualOK, hs, cellWeight_reflect]

theorem edgeTest_reflect (r : Template) (i : ℕ) : edgeTest r i = ratioOK r i := by
  simp only [edgeTest, ratioOK_reflect, Bool.and_self]

theorem cellTest_reflect (r : Template) (i : ℕ) : cellTest r i = dualOK r i := by
  simp only [cellTest, dualOK_reflect, Bool.and_self]

end Favard.DualRows
