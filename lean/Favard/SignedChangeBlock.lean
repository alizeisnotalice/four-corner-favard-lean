import Favard.SignedChangeCovariance

/-! Exact block second moments before any endpoint interaction. -/
noncomputable section
open MeasureTheory Set Filter
namespace Favard

/-- A change in a word lies at least a quarter of its width from the left hull
endpoint. The estimate at the actual normalized left endpoint is pointwise. -/
theorem signedChange_zero_left (k : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1)
    {x : ℝ} (hx : x < (1/4:ℝ)^(k+1)) : signedChange k t x = 0 := by
  have ht : 0 ≤ t := by linarith
  have hp : 0 < 1+t := by linarith
  have h₁ : 1 ≤ normShift t := (le_div_iff₀ hp).mpr (by linarith)
  have h₂ : normShift t ≤ 3/2 := (div_le_iff₀ hp).mpr (by linarith)
  have off (y : ℝ) (hy : y < 0) : y ∉ Icc (0:ℝ) 1 := fun h => hy.not_ge h.1
  induction k generalizing x with
  | zero =>
    norm_num at hx
    by_cases hn : x < 0
    · exact signedChange_off_unit ht 0 (off _ hn)
    have hmem : x ∈ Icc (0:ℝ) 1 := ⟨le_of_not_gt hn,by linarith⟩
    have hmem' : 4*x ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
    unfold signedChange
    rw [Z_succ]
    simp [Z,hmem,hmem',off (4*x-normShift t) (by linarith),
      off (4*x-(3-normShift t)) (by linarith),off (4*x-3) (by linarith)]
  | succ k ih =>
    have hb := pow_le_one₀ (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num) (n := k+1)
    rw [pow_succ] at hx
    have hx' : x < 1/4 := by linarith only [hb,hx]
    rw [signedChange_succ, fourCopies, ih (by linarith only [hx])]
    simp [signedChange_off_unit ht k (off (4*x-normShift t) (by linarith)),
      signedChange_off_unit ht k (off (4*x-(3-normShift t)) (by linarith)),
      signedChange_off_unit ht k (off (4*x-3) (by linarith))]

private theorem endpoint_integral_zero {a : ℝ} (f : ℝ → ℝ) (hf : ∀ x < a, f x = 0) :
    (∫ x in Icc 0 a, f x) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc,
    ae_restrict_of_ae (μ := volume) (s := Icc 0 a) (volume.ae_ne a)] with x hx hne
  exact hf _ (lt_of_le_of_ne hx.2 hne)

theorem signedEndpointPair_zero (i j : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1)
    (h : 4*tilt t ≤ (1/4:ℝ)^(i+1)) : signedEndpointPair i j t = 0 := by
  apply endpoint_integral_zero
  intro x hx
  rw [signedChange_zero_left i hl hu (hx.trans_le h),zero_mul]

theorem signedAncestor_succ_zero (d : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1)
    (h : 4*tilt t ≤ (1/4:ℝ)^(d+1)) : signedAncestor (d+1) t = 0 := by
  rw [signedAncestor,endpoint_integral_zero _ (fun x hx => signedChange_zero_left d hl hu (hx.trans_le h)),mul_zero]

/-- On scales above the endpoint interaction region the signed covariance
matrix is exactly diagonal, including the equality case in the cutoff. -/
theorem signedCovariance_before_interaction (i d : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1)
    (h : 4*tilt t ≤ (1/4:ℝ)^max i d) :
    signedCovariance i (i+d) t = if d=0 then 2*tilt t else 0 := by
  have mono {l : ℕ} (hle : l ≤ max i d) : 4*tilt t ≤ (1/4:ℝ)^l :=
    h.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle)
  rw [signedCovariance_decomposition _ _ hl hu,
    Finset.sum_eq_zero (fun l hl' => signedEndpointPair_zero _ _ hl hu
      (mono ((Finset.mem_range.mp hl').trans_le (le_max_left i d))))]
  simp only [mul_zero,add_zero]
  cases d with
  | zero => rfl
  | succ d =>
    simp only [Nat.succ_ne_zero,↓reduceIte]
    exact signedAncestor_succ_zero _ hl hu (mono (le_max_right _ _))

theorem change_block_sum (k L : ℕ) (t x : ℝ) :
    Z (k+L) t x-Z k t x = ∑ i ∈ Finset.range L, signedChange (k+i) t x := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ,← ih,signedChange,Nat.add_succ]
    ring

/-- Exact covariance sum for an arbitrary finite block of the real counts. -/
theorem change_block_second_moment (k L : ℕ) (t : ℝ) :
    (∫ x, (Z (k+L) t x-Z k t x)^2) =
      ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, signedCovariance (k+i) (k+j) t := by
  have hi (i j : ℕ) : Integrable (fun x => signedChange (k+i) t x*signedChange (k+j) t x) :=
    (integrable_signedChange _ _).mul_bdd (integrable_signedChange _ _).aestronglyMeasurable
      (Eventually.of_forall (signedChange_norm_le (k+j) t))
  simp_rw [change_block_sum, sq,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), signedCovariance]

theorem signedCovariance_comm (i j : ℕ) (t : ℝ) :
    signedCovariance i j t = signedCovariance j i t := by simp only [signedCovariance,mul_comm]

theorem change_block_variance_before_interaction (k L : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1)
    (h : 4*tilt t ≤ (1/4:ℝ)^(k+L-1)) :
    (∫ x, (Z (k+L) t x-Z k t x)^2) = 2*L*tilt t := by
  have H (i j : ℕ) (hi : i < L) (hj : j < L) (hij : i ≤ j) :
      signedCovariance (k+i) (k+j) t = if i=j then 2*tilt t else 0 := by
    have hmax : max (k+i) (j-i) ≤ k+L-1 := by omega
    have H := signedCovariance_before_interaction (k+i) (j-i) hl hu
      (h.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmax))
    rw [show k+i+(j-i)=k+j by omega] at H
    simpa only [show j-i=0 ↔ i=j by omega] using H
  rw [change_block_second_moment]
  have pair (i j : ℕ) (hi : i < L) (hj : j < L) :
      signedCovariance (k+i) (k+j) t = if i=j then 2*tilt t else 0 := by
    rcases le_total i j with h|h
    · exact H i j hi hj h
    · rw [signedCovariance_comm,H j i hj hi h]
      by_cases he : i=j
      · subst j; simp
      · simp [he,Ne.symm he]
  calc
    _ = ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, if i=j then 2*tilt t else 0 :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
        pair i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
    _ = ∑ _i ∈ Finset.range L, 2*tilt t := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [hi]
    _ = _ := by simp; ring

end Favard
