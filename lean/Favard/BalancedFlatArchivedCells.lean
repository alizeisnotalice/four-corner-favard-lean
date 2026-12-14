import Favard.BalancedFlatCheckedActual

/-! Closed-support real witnesses from checked flat-law integer vectors,
with the full shift bounds needed at the last archived endpoint. -/
namespace Favard.BalancedRows.ArchivedCell

open MeasureTheory Favard.BalancedSchedule

noncomputable section

def closedProfile (R : ℕ) (v : ℕ → ℕ) (x : ℝ) : ℝ :=
  if |x| = 1 then 1 else stepProfile R v x

theorem closedProfile_measurable (R : ℕ) (v : ℕ → ℕ) : Measurable (closedProfile R v) :=
  Measurable.ite (measurableSet_eq_fun continuous_abs.measurable measurable_const)
    measurable_const (stepProfile_measurable R v)

theorem closedProfile_even (R : ℕ) (v : ℕ → ℕ) (x : ℝ) :
    closedProfile R v (-x) = closedProfile R v x := by
  simp only [closedProfile, abs_neg, stepProfile_even]

theorem closedProfile_nonneg (R : ℕ) (v : ℕ → ℕ) (x : ℝ) : 0 ≤ closedProfile R v x := by
  unfold closedProfile
  split
  · norm_num
  · exact stepProfile_nonneg ..

theorem closedProfile_support (R : ℕ) (v : ℕ → ℕ) {x : ℝ} (h : 1 < |x|) :
    closedProfile R v x = 0 := by
  rw [closedProfile, ite_eq_right (ne_of_gt h)]
  exact stepProfile_zero _ h.le

theorem closedProfile_ge_one {r : Row} {v : ℕ → ℕ}
    (hR : 0 < r.R) (hcheck : UpperChecked r v) {x : ℝ} (h : |x| ≤ 1) :
    1 ≤ closedProfile r.R v x := by
  by_cases he : |x| = 1
  · rw [closedProfile, ite_eq_left he]
  · rw [closedProfile, ite_eq_right he]
    exact upper_one_le hR hcheck (lt_of_le_of_ne h he)

theorem closedProfile_le {R : ℕ} {v : ℕ → ℕ} (hv : ∀ j, v j < 2^40) (x : ℝ) :
    closedProfile R v x ≤ (2:ℝ)^40 := by
  unfold closedProfile
  split
  · norm_num
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (stepProfile_le (R:=R) (v:=v) (fun j _ => (hv j).le) x)

private theorem eq_endpoint {x : ℝ} (h : |x| = 1) : x = 1 ∨ x = -1 := by
  rcases le_total 0 x with hp|hn
  · exact Or.inl (by simpa only [abs_of_nonneg hp] using h)
  · right
    rw [abs_of_nonpos hn] at h
    linarith only [h]

private theorem endpoint_exception : ∀ᵐ x : ℝ, |x| ≠ 1 := by
  apply ae_iff.mpr
  have hc := (Set.countable_singleton (1:ℝ)).union (Set.countable_singleton (-1:ℝ))
  refine measure_mono_null ?_ (hc.measure_zero volume)
  intro x hx
  exact eq_endpoint (not_not.mp hx)

private theorem endpoint_transfer_eq (r : Row) (hR : 0 < r.R) (v : ℕ → ℕ) (δ : ℝ) :
    ∀ᵐ x : ℝ, flatOperator δ (closedProfile r.R v) x = flatOperator δ (stepProfile r.R v) x := by
  filter_upwards [ae_off_grid r hR δ 1 one_ne_zero] with x hx
  unfold flatOperator
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  unfold closedProfile
  apply ite_eq_right
  intro habs
  have hgrid := hx d
  rw [one_mul] at hgrid
  rcases eq_endpoint habs with h|h
  · rw [h, mul_one, ← Int.cast_natCast, Int.floor_intCast] at hgrid
    exact (lt_irrefl _) hgrid
  · rw [h, mul_neg, mul_one, ← Int.cast_natCast, ← Int.cast_neg, Int.floor_intCast] at hgrid
    exact (lt_irrefl _) hgrid

/-- The endpoint assignment changes the upper profile only on a null set.
The transfer comparison uses the original signed-digit shift bounds. -/
theorem operator_bounds (r : Row) (lo hi : ℕ → ℕ) (hR : 0 < r.R) (he : r.R % 2 = 0)
    (hlo : LowerChecked r lo) (hhi : UpperChecked r hi) {δ η : ℝ}
    (hη : Zones η r.ppm) (hδ : (r.a:ℝ) ≤ r.R*δ ∧ (r.R:ℝ)*δ ≤ r.b)
    (hdlo : -(3/2:ℝ) ≤ δ) (hdhi : δ ≤ 3/2) :
    ∀ᵐ x : ℝ,
      Real.exp (-η)*stepProfile r.R lo x ≤ tiltTransfer (3/2-δ) 0 (stepProfile r.R lo) x ∧
      tiltTransfer (3/2-δ) 0 (closedProfile r.R hi) x ≤ Real.exp η*closedProfile r.R hi x := by
  have hppm : r.ppm ≤ 1000000 := by
    rcases hη with ⟨_,hp⟩|⟨_,hp⟩ <;> rw [hp] <;> decide
  have hab := checked_ae r lo hi hR he hppm hlo hhi hδ hdlo hdhi
  have hc := zone_comparison hη
  filter_upwards [hab, endpoint_exception, endpoint_transfer_eq r hR hi δ] with x hx he ht
  constructor
  · rw [← flatOperator_eq_actual]
    exact (mul_le_mul_of_nonneg_right hc.1 (stepProfile_nonneg ..)).trans hx.1
  · rw [← flatOperator_eq_actual, ht, closedProfile, ite_eq_right he]
    exact hx.2.trans (mul_le_mul_of_nonneg_right hc.2 (stepProfile_nonneg ..))

theorem cell_tests (r : Row) (lo hi : ℕ → ℕ) (hR : 0 < r.R) (he : r.R % 2 = 0)
    (hlo : LowerChecked r lo) (hhi : UpperChecked r hi)
    (hloB : ∀ j, lo j < 2^40) (hhiB : ∀ j, hi j < 2^40) {δ η : ℝ}
    (hη : Zones η r.ppm) (hδ : (r.a:ℝ) ≤ r.R*δ ∧ (r.R:ℝ)*δ ≤ r.b)
    (hdlo : -(3/2:ℝ) ≤ δ) (hdhi : δ ≤ 3/2) :
    ∃ gLo gHi : ℝ → ℝ, Measurable gLo ∧ Measurable gHi ∧
      (∀ x, gLo (-x) = gLo x ∧ gHi (-x) = gHi x) ∧
      (∀ x, 0 ≤ gLo x ∧ gLo x ≤ (2:ℝ)^40*r.R*FlatCompact.triangle x) ∧
      (∀ x, |x| ≤ 43/50 → 1 ≤ gLo x) ∧
      (∀ x, 0 ≤ gHi x ∧ gHi x ≤ (2:ℝ)^40) ∧
      (∀ x, |x| ≤ 1 → 1 ≤ gHi x) ∧
      (∀ x, 1 < |x| → gHi x = 0) ∧
      ∀ᵐ x : ℝ, Real.exp (-η)*gLo x ≤ tiltTransfer (3/2-δ) 0 gLo x ∧
        tiltTransfer (3/2-δ) 0 gHi x ≤ Real.exp η*gHi x := by
  refine ⟨stepProfile r.R lo, closedProfile r.R hi, stepProfile_measurable ..,
    closedProfile_measurable .., (fun x => ⟨stepProfile_even .., closedProfile_even ..⟩),
    ?_, ?_, (fun x => ⟨closedProfile_nonneg .., closedProfile_le hhiB x⟩),
    (fun _ hx => closedProfile_ge_one hR hhi hx),
    (fun _ hx => closedProfile_support _ _ hx), operator_bounds r lo hi hR he hlo hhi hη hδ hdlo hdhi⟩
  · intro x
    refine ⟨stepProfile_nonneg .., ?_⟩
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (lower_tent_of_checked (B:=2^40) hR hlo (fun j _ => (hloB j).le) x)
  · intro x hx
    exact lower_one_le hR hlo (hx.trans_lt (by norm_num))

#print axioms cell_tests

end

end Favard.BalancedRows.ArchivedCell
