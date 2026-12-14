import Favard.SignedChangeBlock
import Favard.SignedChangePulse

/-! Summability of the ancestor terms in the signed covariance. There is a
direct proof by contraction of the spatial primitive. Below the left quarter
there is exactly one possible child, and elsewhere there are at most two. -/
noncomputable section
open MeasureTheory Set Filter
namespace Favard

def changePrimitive (k : ℕ) (t x : ℝ) : ℝ := ∫ y in Iic x, signedChange k t y

theorem changePrimitive_zero_left (k : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1)
    {x : ℝ} (hx : x ≤ (1/4:ℝ)^(k+1)) : changePrimitive k t x = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Iic x) measurableSet_Iic,
    ae_restrict_of_ae (μ := volume) (s := Iic x) (volume.ae_ne x)] with y hy hyx
  exact signedChange_zero_left k hl hu ((lt_of_le_of_ne hy hyx).trans_le hx)

theorem changePrimitive_off (k : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) {x : ℝ}
    (hx : x ≤ 0 ∨ 1 ≤ x) : changePrimitive k t x = 0 := by
  rcases hx with hx|hx
  · exact changePrimitive_zero_left k hl hu (hx.trans (by positivity))
  · unfold changePrimitive
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero,integral_signedChange]
    intro y hy
    exact signedChange_off_unit (by linarith) k (fun h => hy (h.2.trans hx))

private theorem integral_change_interval (k : ℕ) (t a b : ℝ) :
    (∫ y in a..b, signedChange k t y) = changePrimitive k t b-changePrimitive k t a :=
  (intervalIntegral.integral_Iic_sub_Iic (integrable_signedChange k t).integrableOn
    (integrable_signedChange k t).integrableOn).symm

theorem changePrimitive_succ (k : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) (x : ℝ) :
    changePrimitive (k+1) t x = (1/4:ℝ)*fourCopies t (changePrimitive k t) x := by
  have hp : 0 < 1+t := by linarith
  have h₁ : 1 ≤ normShift t := (le_div_iff₀ hp).mpr (by linarith)
  have h₂ : normShift t ≤ 3/2 := (div_le_iff₀ hp).mpr (by linarith)
  have h (c : ℝ) (hc : 0 ≤ c) :
      (∫ y in (0:ℝ)..x, signedChange k t (4*y-c)) = (1/4:ℝ)*changePrimitive k t (4*x-c) := by
    rw [intervalIntegral.integral_comp_mul_sub _ (by norm_num : (4:ℝ) ≠ 0),integral_change_interval,
      changePrimitive_off k hl hu (.inl (by linarith : 4*0-c≤0)),sub_zero,smul_eq_mul,one_div]
  have hi (c : ℝ) : IntervalIntegrable (fun y : ℝ => signedChange k t (4*y-c)) volume 0 x :=
    (((integrable_signedChange k t).comp_sub_right c).comp_mul_left' (R := (4:ℝ)) (by norm_num)).intervalIntegrable
  have h0 : IntervalIntegrable (fun y : ℝ => signedChange k t (4*y)) volume 0 x := by simpa using hi 0
  have h01 : IntervalIntegrable (fun y : ℝ => signedChange k t (4*y)+signedChange k t (4*y-normShift t)) volume 0 x := h0.add (hi _)
  have h012 : IntervalIntegrable (fun y : ℝ => signedChange k t (4*y)+signedChange k t (4*y-normShift t)+
      signedChange k t (4*y-(3-normShift t))) volume 0 x := h01.add (hi _)
  have he := integral_change_interval (k+1) t 0 x
  rw [changePrimitive_off (k+1) hl hu (.inl le_rfl), sub_zero] at he
  rw [← he,signedChange_succ]
  unfold fourCopies
  rw [intervalIntegral.integral_add h012 (hi 3), intervalIntegral.integral_add h01 (hi _),
    intervalIntegral.integral_add h0 (hi _), show (∫ y in (0:ℝ)..x, signedChange k t (4*y)) =
      (1/4:ℝ)*changePrimitive k t (4*x) by simpa using h 0 le_rfl,
    h _ (by linarith),h _ (by linarith),h _ (by norm_num)]
  ring

private theorem changeBand_nonneg (u v x : ℝ) : 0 ≤ changeBand u v x := by
  unfold changeBand
  exact indicator_nonneg (fun _ _ => zero_le_one) _

theorem changePrimitive_zero_bound {t : ℝ} (hl : 1/2 ≤ t) (x : ℝ) :
    |changePrimitive 0 t x| ≤ tilt t := by
  let p := tilt t
  have hp : 0 ≤ p := div_nonneg (by linarith) (by linarith)
  have hb : Integrable (birthPulse p) := integrable_changeBand _ _
  have hd : Integrable (deathPulse p) := (integrable_changeBand _ _).add (integrable_changeBand _ _)
  have hbpos (y : ℝ) : 0 ≤ birthPulse p y := changeBand_nonneg _ _ _
  have hdpos (y : ℝ) : 0 ≤ deathPulse p y := add_nonneg (changeBand_nonneg _ _ _) (changeBand_nonneg _ _ _)
  let S := Iic x
  have hB : (∫ y in S, birthPulse p y) ≤ p :=
    (setIntegral_le_integral hb (Eventually.of_forall hbpos)).trans_eq (integral_birthPulse hp)
  have hD : (∫ y in S, deathPulse p y) ≤ p :=
    (setIntegral_le_integral hd (Eventually.of_forall hdpos)).trans_eq (integral_deathPulse hp)
  unfold changePrimitive
  rw [integral_congr_ae (ae_restrict_of_ae (signedChange_zero_pulses hl)),
    integral_sub hb.integrableOn hd.integrableOn,abs_le]
  change -p ≤ (∫ y in S, birthPulse p y) - ∫ y in S, deathPulse p y ∧
    (∫ y in S, birthPulse p y) - (∫ y in S, deathPulse p y) ≤ p
  constructor <;> linarith only [hB,hD,integral_nonneg (μ := volume.restrict S) hbpos,
    integral_nonneg (μ := volume.restrict S) hdpos]

private theorem two_active_bound {t M : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) (f : ℝ → ℝ)
    (hf : ∀ x, |f x| ≤ M) (hoff : ∀ x, x ≤ 0 ∨ 1 ≤ x → f x = 0) (x : ℝ) :
    |fourCopies t f x| ≤ 2*M := by
  have hp : 0 < 1+t := by linarith
  have h₁ : 1 ≤ normShift t := (le_div_iff₀ hp).mpr (by linarith)
  have h₂ : normShift t ≤ 3/2 := (div_le_iff₀ hp).mpr (by linarith)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf 0)
  unfold fourCopies
  by_cases h : x ≤ 1/4
  · rw [hoff (4*x-normShift t) (.inl (by linarith)),hoff (4*x-(3-normShift t)) (.inl (by linarith)),
      hoff (4*x-3) (.inl (by linarith))]
    simpa using (hf (4*x)).trans (by linarith : M ≤ 2*M)
  rw [hoff (4*x) (.inr (by linarith)),zero_add]
  by_cases h' : x ≤ 3/4
  · rw [hoff (4*x-3) (.inl (by linarith)),add_zero]
    exact (abs_add_le _ _).trans (by linarith only [hf (4*x - normShift t), hf (4*x-(3-normShift t))])
  · rw [hoff (4*x-normShift t) (.inr (by linarith)),hoff (4*x-(3-normShift t)) (.inr (by linarith))]
    simpa using (hf (4*x-3)).trans (by linarith : M ≤ 2*M)

theorem changePrimitive_decay (k : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) (x : ℝ) :
    |changePrimitive k t x| ≤ (1/2:ℝ)^k*tilt t := by
  induction k generalizing x with
  | zero => simpa using changePrimitive_zero_bound hl x
  | succ k ih =>
    rw [changePrimitive_succ k hl hu,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/4),pow_succ]
    have h := two_active_bound hl hu (changePrimitive k t) ih (fun _ => changePrimitive_off k hl hu) x
    linarith only [h]

private theorem primitive_partial_sum (N : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) (x : ℝ) :
    ∑ j ∈ Finset.range N, |changePrimitive j t x| ≤ 2*tilt t := by
  have hp : 0 ≤ tilt t := div_nonneg (by linarith) (by linarith)
  calc
    _ ≤ ∑ j ∈ Finset.range N, (1/2:ℝ)^j*tilt t :=
      Finset.sum_le_sum fun j _ => changePrimitive_decay j hl hu x
    _ = (∑ j ∈ Finset.range N, (1/2:ℝ)^j)*tilt t := by rw [Finset.sum_mul]
    _ ≤ 2*tilt t := by
      apply mul_le_mul_of_nonneg_right _ hp
      have h := geom_sum_mul (1/2:ℝ) N
      linarith [show (0:ℝ) ≤ (1/2:ℝ)^N by positivity]

/-- The one surviving left child gives an additional factor proportional to
the endpoint. This finite bound is uniform in N and needs no slope averaging. -/
theorem changePrimitive_endpoint_sum (N : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) :
    ∑ j ∈ Finset.range N, |changePrimitive j t x| ≤ 8*tilt t*x := by
  have hp : 0 ≤ tilt t := div_nonneg (by linarith) (by linarith)
  have ht : 0 < 1+t := by linarith
  have h₁ : 1 ≤ normShift t := (le_div_iff₀ ht).mpr (by linarith)
  have h₂ : normShift t ≤ 3/2 := (div_le_iff₀ ht).mpr (by linarith)
  induction N generalizing x with
  | zero => simp; positivity
  | succ N ih =>
    by_cases h : 1/4 ≤ x
    · exact (primitive_partial_sum _ hl hu x).trans (by nlinarith [mul_nonneg hp (sub_nonneg.mpr h)])
    have h0 := changePrimitive_zero_left 0 hl hu (x := x) (by simpa using le_of_not_ge h)
    have he (j : ℕ) : |changePrimitive (j+1) t x| = (1/4:ℝ)*|changePrimitive j t (4*x)| := by
      rw [changePrimitive_succ j hl hu, fourCopies,
        changePrimitive_off j hl hu (.inl (by linarith : 4*x-normShift t ≤ 0)),
        changePrimitive_off j hl hu (.inl (by linarith : 4*x-(3-normShift t) ≤ 0)),
        changePrimitive_off j hl hu (.inl (by linarith : 4*x-3 ≤ 0))]
      simp [abs_mul]
    rw [Finset.sum_range_succ',h0,abs_zero,add_zero]
    simp_rw [he]
    rw [← Finset.mul_sum]
    linarith only [ih (x := 4*x) (by linarith)]

theorem signedAncestor_eq_primitive (d : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    signedAncestor (d+1) t = (1/2:ℝ)*changePrimitive d t (4*tilt t) := by
  have hp : 0 ≤ 4*tilt t := mul_nonneg (by norm_num) (div_nonneg (by linarith) (by linarith))
  rw [signedAncestor,← Measure.restrict_congr_set (μ := volume)
    (Ioc_ae_eq_Icc (a := (0:ℝ)) (b := 4*tilt t)), ← intervalIntegral.integral_of_le hp,
    integral_change_interval, changePrimitive_off d hl hu (.inl le_rfl),sub_zero]

/-- All positive-lag ancestor terms cost at most 16p², at each individual slope. -/
theorem signedAncestor_sum_le (N : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    ∑ d ∈ Finset.range N, |signedAncestor (d+1) t| ≤ 16*(tilt t)^2 := by
  simp_rw [signedAncestor_eq_primitive _ hl hu, abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  rw [← Finset.mul_sum]
  have H := changePrimitive_endpoint_sum N hl hu (x := 4*tilt t)
    (mul_nonneg (by norm_num) (div_nonneg (by linarith) (by linarith)))
  linarith only [H]

end Favard
