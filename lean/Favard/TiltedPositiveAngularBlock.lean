import Favard.TiltedPositiveAngularPaths

/-! One frozen block in the angular positive-moment estimate. -/

noncomputable section
open MeasureTheory Set Filter Finset Classical
namespace Favard.TiltedPositiveAngular

open Favard.BalancedSchedule Favard.TiltedPositive

def activeWeight (B : Set ℝ) (P : List ℤ) (d : Words P) : ℝ :=
  wordWeight P d * (if active B (digits P d) then 1 else 0)

theorem activeMass_eq (B : Set ℝ) (P : List ℤ) : activeMass B P = ∑ d, activeWeight B P d := rfl

theorem activeWeight_nonneg (B : Set ℝ) (P : List ℤ) (d : Words P) : 0 ≤ activeWeight B P d := by
  unfold activeWeight
  exact mul_nonneg (wordWeight_nonneg P d) (by split <;> norm_num)

private theorem wide_nonneg (x : ℝ) : 0 ≤ wide x := by
  by_cases hx : x ∈ Set.Icc (-3) (3 : ℝ) <;> simp [wide, hx]

def diameterBound (B : Set ℝ) (ℓ : ℝ) : Prop := ∀ u ∈ B, ∀ v ∈ B, |u-v| ≤ ℓ

/-- Every active child word is seen by the frozen suffix test at every point of the child. -/
theorem childMass_le (P : List ℤ) (h : ℤ) (v : ℕ) (hv : v ≤ P.length)
    {B S : Set ℝ} {U u c : ℝ} (hU : U ∈ B) (hu : u ∈ S) (hSB : S ⊆ B) (hB : B ⊆ strip)
    (hc : c ≤ 1/2) (hBdiam : diameterBound B (c/(4:ℝ)^P.length))
    (hSdiam : diameterBound S (c/(4:ℝ)^(P.length+v))) :
    activeMass S (P++List.replicate v h) ≤
      ∑ d : Words P, activeWeight B P d * (((tiltTransfer U h)^[v]) wide) (state (digits P d) u) := by
  unfold activeMass
  rw [wordSum_append]
  unfold wordSum
  apply sum_le_sum
  intro d _
  have hprefix (e : Words (List.replicate v h))
      (he : active S (digits P d ++ digits _ e)) : active B (digits P d) := by
    obtain ⟨z,hz,ha⟩ := he
    refine ⟨z,hSB hz,?_⟩
    have ha' : |follow z (digits _ e) (state (digits P d) z)| < 1 := by
      simpa only [state, follow_append] using ha
    exact follow_preserves_exterior (hB (hSB hz)) _ ha'
  by_cases hd : active B (digits P d)
  · rw [activeWeight, ite_eq_left hd, mul_one, ← run_replicate, ← wordSum_follow]
    apply mul_le_mul_of_nonneg_left _ (wordWeight_nonneg P d)
    unfold wordSum
    apply sum_le_sum
    intro e _
    apply mul_le_mul_of_nonneg_left _ (wordWeight_nonneg _ e)
    dsimp only
    by_cases he : active S (digits P d ++ digits _ e)
    · rw [ite_eq_left he]
      obtain ⟨z,hz,ha⟩ := he
      have hw := freeze_wide (d := digits P d) (e := digits (List.replicate v h) e)
        (U := U) (u := u) (v := z) (c := c)
        (by simpa [digits_length] using hv) hc ha.le
        (by simpa [digits_length] using hSdiam u hu z hz)
        (by simpa [digits_length] using hBdiam u (hSB hu) U hU)
      simp [wide, abs_le.mp hw]
    · simpa only [ite_eq_right he] using wide_nonneg (follow U (digits _ e) (state (digits P d) u))
  · have hz (e : Words (List.replicate v h)) : ¬ active S (digits P d ++ digits _ e) :=
      fun he => hd (hprefix e he)
    simp [activeWeight, hd, hz]

theorem integral_state_le (d : List PairDigit) {f : ℝ → ℝ} (hf : Integrable f)
    (hn : ∀ x, 0 ≤ f x) (S : Set ℝ) :
    IntegrableOn (fun u => f (state d u)) S ∧
      (∫ u in S, f (state d u)) ≤ ((4:ℝ)^d.length)⁻¹ * ∫ x, f x := by
  obtain ⟨a,b,ha,he⟩ := state_affine d
  have hpos : 0 < (4:ℝ)^d.length := by positivity
  have han : a < 0 := ha.trans_lt (neg_lt_zero.mpr hpos)
  have hle : (4:ℝ)^d.length ≤ |a| := by rw [abs_of_neg han]; linarith only [ha]
  obtain ⟨hI,h⟩ := integral_affine_le hf hn han.ne b S
  simp_rw [he]
  exact ⟨hI,h.trans (mul_le_mul_of_nonneg_right
    ((inv_le_inv₀ (abs_pos.mpr han.ne) hpos).mpr hle) (integral_nonneg hn))⟩

/-- Summing the child masses once uses a single affine integral per active prefix. -/
theorem block_estimate {ι : Type*} [Fintype ι] (P : List ℤ) (h : ℤ) (v : ℕ)
    (hv : v ≤ P.length) {r : ℕ} (hr : 0 < r) {C ρ : ℝ} (hm : SpatialMoment h r C ρ)
    {B : Set ℝ} (kids : ι → Set ℝ) {U c : ℝ} (hU : U ∈ B) (hB : B ⊆ strip)
    (hc : c ≤ 1/2) (hBdiam : diameterBound B (c/(4:ℝ)^P.length))
    (hsub : ∀ i, kids i ⊆ B) (hmeas : ∀ i, MeasurableSet (kids i))
    (hdisj : Pairwise fun i j => Disjoint (kids i) (kids j))
    (hdiam : ∀ i, diameterBound (kids i) (c/(4:ℝ)^(P.length+v))) :
    (∑ i, volume.real (kids i) * (activeMass (kids i) (P++List.replicate v h))^r) ≤
      ((4:ℝ)^P.length)⁻¹ * (activeMass B P)^r * ((3:ℝ)^r*C*ρ^v) := by
  let F : ℝ → ℝ := ((tiltTransfer U h)^[v]) wide
  let w := activeWeight B P
  let A := activeMass B P
  let G u := A^(r-1) * ∑ d : Words P, w d * (F (state (digits P d) u))^r
  obtain ⟨hI,hR⟩ := wide_moment hr hm U (hB hU) v
  change Integrable (fun x => (F x)^r) at hI
  have hF (x : ℝ) : 0 ≤ F x := by
    change 0 ≤ ((tiltTransfer U h)^[v]) wide x
    rw [← run_replicate]
    exact run_nonneg U _ wide_nonneg x
  have hstate (d : Words P) (S : Set ℝ) :=
    integral_state_le (digits P d) hI (fun x => pow_nonneg (hF x) r) S
  have hG : Integrable G := by
    exact (integrable_finsetSum _ fun d _ =>
      (integrableOn_univ.mp (hstate d univ).1).const_mul (w d)).const_mul _
  have hpoint (i : ι) (u : ℝ) (hu : u ∈ kids i) :
      (activeMass (kids i) (P++List.replicate v h))^r ≤ G u := by
    have h := childMass_le P h v hv hU hu (hsub i) hB hc hBdiam (hdiam i)
    refine (pow_le_pow_left₀ (activeMass_nonneg _ _) h r).trans ?_
    have hj := weighted_pow_le (S := (univ : Finset (Words P))) hr w
      (fun d => F (state (digits P d) u)) (fun d _ => activeWeight_nonneg B P d) (fun d _ => hF _)
    simpa only [G, A, activeMass_eq] using hj
  calc
    _ ≤ ∑ i, ∫ u in kids i, G u := by
      apply sum_le_sum
      intro i _
      exact setIntegral_ge_of_const_le (hmeas i)
        ((measure_mono ((hsub i).trans hB)).trans_lt isCompact_Icc.measure_lt_top).ne
        (hpoint i) hG.integrableOn
    _ = ∫ u in ⋃ i, kids i, G u := (integral_iUnion_fintype hmeas hdisj (fun _ => hG.integrableOn)).symm
    _ = A^(r-1) * ∑ d : Words P, w d * (∫ u in ⋃ i, kids i, (F (state (digits P d) u))^r) := by
      unfold G
      rw [integral_const_mul, integral_finsetSum _ (fun d _ => ((hstate d _).1).const_mul (w d))]
      congr 1
      exact sum_congr rfl fun d _ => integral_const_mul _ _
    _ ≤ A^(r-1) * ∑ d : Words P, w d * (((4:ℝ)^P.length)⁻¹ * ((3:ℝ)^r*C*ρ^v)) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (activeMass_nonneg B P) _)
      apply sum_le_sum
      intro d _
      apply mul_le_mul_of_nonneg_left _ (activeWeight_nonneg B P d)
      refine ((hstate d _).2).trans ?_
      rw [digits_length]
      exact mul_le_mul_of_nonneg_left hR (by positivity)
    _ = _ := by
      rw [← sum_mul, ← activeMass_eq, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
      ring

end Favard.TiltedPositiveAngular

#print axioms Favard.TiltedPositiveAngular.childMass_le
#print axioms Favard.TiltedPositiveAngular.block_estimate
