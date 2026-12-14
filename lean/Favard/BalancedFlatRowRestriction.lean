import Favard.BalancedFlatEndpointAdapter

/-! A uniform integer witness on one parameter interval also certifies its subintervals. -/
namespace Favard.BalancedRows

private theorem minMaxAt_contains (v : ℤ → ℕ) (i : ℤ) {n k : ℕ} (hk : k ≤ n) :
    minAt v i n ≤ v (i+k) ∧ v (i+k) ≤ maxAt v i n := by
  induction n with
  | zero => simp [show k = 0 by omega, minAt, maxAt]
  | succ n ih =>
    by_cases h : k ≤ n
    · exact ⟨(min_le_left ..).trans (ih h).1, (ih h).2.trans (le_max_left ..)⟩
    · have hk' : k = n+1 := by omega
      subst k
      exact ⟨min_le_right .., le_max_right ..⟩

private theorem minMaxAt_bounds (v : ℤ → ℕ) (i : ℤ) (n lo hi : ℕ)
    (h : ∀ k ≤ n, lo ≤ v (i+k) ∧ v (i+k) ≤ hi) :
    lo ≤ minAt v i n ∧ maxAt v i n ≤ hi := by
  induction n with
  | zero => simpa [minAt,maxAt] using h 0 le_rfl
  | succ n ih =>
    have h₁ := ih (fun k hk => h k (hk.trans n.le_succ))
    have h₂ := h (n+1) le_rfl
    exact ⟨le_min h₁.1 h₂.1, max_le h₁.2 h₂.2⟩

private theorem box_restrict {r s : Row} (hR : r.R=s.R)
    (hl : s.a ≤ r.a) (hr : r.b ≤ s.b) (hab : r.a ≤ r.b) (d : Digit) :
    boxLeft s d ≤ boxLeft r d ∧ boxRight r d ≤ boxRight s d := by
  let c := digitValue d.2 - digitValue d.1
  have hab' : s.a ≤ s.b := hl.trans (hab.trans hr)
  have hl' : (s.a:ℤ) ≤ r.a := by exact_mod_cast hl
  have hr' : (r.b:ℤ) ≤ s.b := by exact_mod_cast hr
  have habr : (r.a:ℤ) ≤ r.b := by exact_mod_cast hab
  have habs : (s.a:ℤ) ≤ s.b := by exact_mod_cast hab'
  unfold boxLeft boxRight
  rw [hR]
  change _ + min (c*s.a) (c*s.b) ≤ _ + min (c*r.a) (c*r.b) ∧
    _ + max (c*r.a) (c*r.b) ≤ _ + max (c*s.a) (c*s.b)
  rcases le_total 0 c with hp | hn
  · rw [min_eq_left (mul_le_mul_of_nonneg_left habs hp), max_eq_right (mul_le_mul_of_nonneg_left habs hp),
        min_eq_left (mul_le_mul_of_nonneg_left habr hp), max_eq_right (mul_le_mul_of_nonneg_left habr hp)]
    exact ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_left hl' hp),
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hr' hp)⟩
  · rw [min_eq_right (mul_le_mul_of_nonpos_left habs hn), max_eq_left (mul_le_mul_of_nonpos_left habs hn),
        min_eq_right (mul_le_mul_of_nonpos_left habr hn), max_eq_left (mul_le_mul_of_nonpos_left habr hn)]
    exact ⟨add_le_add le_rfl (mul_le_mul_of_nonpos_left hr' hn),
      add_le_add le_rfl (mul_le_mul_of_nonpos_left hl' hn)⟩

private theorem envelope_restrict {r s : Row} (hR : r.R=s.R)
    (hl : s.a ≤ r.a) (hr : r.b ≤ s.b) (hab : r.a ≤ r.b)
    (v : ℕ → ℕ) (j : ℕ) (d : Digit) :
    lowerAt s v j d ≤ lowerAt r v j d ∧ upperAt r v j d ≤ upperAt s v j d := by
  obtain ⟨hL,hU⟩ := box_restrict hR hl hr hab d
  unfold lowerAt upperAt
  rw [hR]
  have hbox : boxLeft r d ≤ boxRight r d := by
    unfold boxLeft boxRight
    apply add_le_add le_rfl
    exact (min_le_left _ _).trans (le_max_left _ _)
  apply minMaxAt_bounds
  intro k hk
  let offset := (boxLeft r d + (k:ℤ) - boxLeft s d).toNat
  have he : (offset:ℤ) = boxLeft r d + (k:ℤ) - boxLeft s d := by
    dsimp [offset]
    exact Int.toNat_of_nonneg (by omega)
  have hsize : offset ≤ (boxRight s d+3-boxLeft s d).toNat := by
    omega
  have hz := minMaxAt_contains (edge s.R v) (4*(j:ℤ)+boxLeft s d) hsize
  have hid : 4*(j:ℤ)+boxLeft s d+offset = 4*(j:ℤ)+boxLeft r d+k := by omega
  simpa only [hid] using hz

private theorem mappedSum_le {α : Type*} (xs : List α) (f g : α → ℕ)
    (h : ∀ x, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => exact Nat.add_le_add (h x) ih

theorem rawFlatRow_of_subinterval {r s : Row} (hR : r.R=s.R) (hppm : r.ppm=s.ppm)
    (hl : s.a ≤ r.a) (hr : r.b ≤ s.b) (hab : r.a ≤ r.b)
    (h : rawFlatRow s) : rawFlatRow r := by
  obtain ⟨lo,hi,hlo,hhi⟩ := h
  refine ⟨lo,hi,⟨by simpa only [hR] using hlo.1,?_⟩,?_⟩
  · intro j hj
    have hj' : j < s.R := by simpa only [hR] using hj
    refine ⟨by simpa only [hR] using (hlo.2 j hj').1,?_⟩
    rw [hppm]
    refine (hlo.2 j hj').2.trans (Nat.mul_le_mul_left _ ?_)
    exact mappedSum_le digitList _ _ (fun d => Nat.mul_le_mul_left _ (envelope_restrict hR hl hr hab lo j d).1)
  · intro j hj
    have hj' : j < s.R := by simpa only [hR] using hj
    refine ⟨(hhi j hj').1,?_⟩
    rw [hppm]
    refine (Nat.mul_le_mul_left _ ?_).trans (hhi j hj').2
    exact mappedSum_le digitList _ _ (fun d => Nat.mul_le_mul_left _ (envelope_restrict hR hl hr hab hi j d).2)

end Favard.BalancedRows
