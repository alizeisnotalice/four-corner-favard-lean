import Favard.BalancedEndpointInverseVerified
import Favard.RelativeBinsCore


/-! Transfer finite fifth inverse moment rows to the normalized balanced profile. -/
noncomputable section
open Set MeasureTheory

namespace Favard.BalancedEndpointInverse

/-- A positive number of consecutive closed cells covers its full closed span. -/
theorem consecutiveCover {n : ℕ} (hn : 0 < n) (base : ℕ) {x : ℝ}
    (hx : x ∈ Icc (base:ℝ) ((base+n:ℕ):ℝ)) :
    ∃ i : Fin n, x ∈ Icc ((base+i.val:ℕ):ℝ) ((base+i.val+1:ℕ):ℝ) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases h : x ≤ (↑(base+k) : ℝ)
    · by_cases hk : 0 < k
      · obtain ⟨j,hj⟩ := ih hk ⟨hx.1,h⟩
        exact ⟨j.castSucc,hj⟩
      · have hk' : k = 0 := by omega
        subst k
        exact ⟨0,hx⟩
    · exact ⟨⟨k,Nat.lt_succ_self _⟩,⟨le_of_not_ge h,hx.2⟩⟩

theorem consecutiveRelativeFifth {num den R base n : ℕ}
    (hden : 0 < den) (hn : 0 < n) (rows : Fin n → Template)
    (checked : ∀ i, Checked (rows i) num den)
    (coordinates : ∀ i, (rows i).R = R ∧ (rows i).A = base+i.val ∧ (rows i).B = base+i.val+1)
    {a b : ℝ} (hb : b < 1)
    (ha : (base:ℝ) ≤ R*(3*a)) (hb' : R*(3*b) ≤ ((base+n:ℕ):ℝ)) :
    ∀ ε ∈ Ioo (0:ℝ) 1, ∃ H ≥ (0:ℝ), ∀ s ∈ Icc a b, ∀ k : ℕ,
      (∫ x in Icc (-1+ε) (1-ε), (relativeProfile k s x)⁻¹^5) ≤ H*((num:ℝ)/den)^k := by
  intro ε hε
  have covers (s : ℝ) (hs : s ∈ Icc a b) :
      ∃ i, (rows i).R*(3*s) ∈ Icc ((rows i).A:ℝ) ((rows i).B:ℝ) := by
    have hR : (0:ℝ) ≤ R := by positivity
    obtain ⟨i,hi⟩ := consecutiveCover hn base (x := R*(3*s))
      ⟨ha.trans (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hR),
        (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hR).trans hb'⟩
    exact ⟨i, by simpa only [(coordinates i).1,(coordinates i).2.1,(coordinates i).2.2] using hi⟩
  obtain ⟨H,hH,h⟩ := familyAt hden rows checked (Icc a b) covers hε.1 hε.2
  refine ⟨H,hH,fun s hs k => ?_⟩
  have he : (fun x => relativeProfile k s x) = frozenTail k s :=
    DualSpatial.transferProfile_eq_frozenTail k (hs.2.trans_lt hb)
  simpa only [he] using (h s hs k).2

end Favard.BalancedEndpointInverse
