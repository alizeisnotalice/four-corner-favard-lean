import Favard.SignedChange
import Favard.AveragedEnergy

/-! The exact covariance decomposition in signed-increments (3), at every finite
depth, in the normalized spatial coordinate and the actual physical slope. -/
noncomputable section
open MeasureTheory Set Filter
namespace Favard

def signedCovariance (i j : ℕ) (t : ℝ) : ℝ := ∫ x, signedChange i t x*signedChange j t x

def signedEndpointPair (i j : ℕ) (t : ℝ) : ℝ :=
  ∫ x in Icc 0 (4*tilt t), signedChange i t x*signedChange j t (4*tilt t-x)

def signedAncestor : ℕ → ℝ → ℝ
  | 0, t => 2*tilt t
  | d+1, t => (1/2:ℝ)*∫ x in Icc 0 (4*tilt t), signedChange d t x

private theorem change_product {f : ℝ → ℝ} (hi : Integrable f) (k : ℕ) (t : ℝ) :
    Integrable (fun x => f x*signedChange k t x) :=
  hi.mul_bdd (integrable_signedChange k t).aestronglyMeasurable
    (Eventually.of_forall (signedChange_norm_le k t))

private theorem change_product_reflect {f : ℝ → ℝ} (hi : Integrable f) (k : ℕ) (t a : ℝ) :
    Integrable (fun x => f x*signedChange k t (a-x)) :=
  hi.mul_bdd ((integrable_signedChange k t).comp_sub_left a).aestronglyMeasurable
    (Eventually.of_forall fun x => signedChange_norm_le k t (a-x))

private theorem unit_mul_change {t : ℝ} (ht : 0 ≤ t) (k : ℕ) (x : ℝ) :
    Z 0 t x*signedChange k t x = signedChange k t x := by
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · simp [Z,hx]
  · simp [signedChange_off_unit ht k hx]

theorem signedCovariance_succ (i j : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    signedCovariance (i+1) (j+1) t = signedCovariance i j t + (1/2:ℝ)*signedEndpointPair i j t := by
  have ht : 0 ≤ t := by linarith
  unfold signedCovariance signedEndpointPair
  rw [signedChange_succ i,signedChange_succ j]
  exact integral_fourCopies_pair hl hu _ _ (fun _ => signedChange_off_unit ht i)
    (fun _ => signedChange_off_unit ht j) (signedChange_reflect i t) (signedChange_reflect j t)
    (change_product (integrable_signedChange i t) j t) (change_product_reflect (integrable_signedChange i t) j t _)

private theorem param_unit {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    0 ≤ 4*tilt t ∧ 4*tilt t ≤ 1 := by
  have h : 0 < 1+t := by linarith
  unfold tilt
  constructor
  · exact mul_nonneg (by norm_num) (div_nonneg (by linarith) h.le)
  · rw [← mul_div_assoc,div_le_iff₀ h]; linarith

theorem signedCovariance_zero_succ (d : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    signedCovariance 0 (d+1) t = signedAncestor (d+1) t := by
  have ht : 0 ≤ t := by linarith
  let a := 4*tilt t
  have hp := param_unit hl hu
  have hz : ∀ x ∉ Icc (0:ℝ) 1, Z 0 t x = 0 := by intro x hx; simp [Z,hx]
  have h₀ (k : ℕ) : (∫ x, Z 0 t x*signedChange k t x) = 0 := by
    simp_rw [unit_mul_change ht,integral_signedChange]
  have H := integral_fourCopies_pair hl hu (Z 0 t) (signedChange d t) hz
    (fun _ => signedChange_off_unit ht d) (Z_reflect 0 t) (signedChange_reflect d t)
    (change_product (integrable_Z 0 t) d t) (change_product_reflect (integrable_Z 0 t) d t _)
  change (∫ x, Z 1 t x * fourCopies t (signedChange d t) x) = _ at H
  rw [← signedChange_succ, h₀, zero_add] at H
  have href : (∫ x in Icc 0 a, Z 0 t x*signedChange d t (a-x)) = ∫ x in Icc 0 a, signedChange d t x := by
    calc
      _ = ∫ x in Icc 0 a, signedChange d t (a-x) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro x hx
        have hh : x ∈ Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans hp.2⟩
        simp [Z,hh]
      _ = _ := by
        rw [← Measure.restrict_congr_set (μ := volume) (Ioc_ae_eq_Icc (a := (0:ℝ)) (b := a)),
          ← intervalIntegral.integral_of_le hp.1, ← intervalIntegral.integral_of_le hp.1,
          intervalIntegral.integral_comp_sub_left]
        simp [a]
  change (∫ x, (Z 1 t x-Z 0 t x)*signedChange (d+1) t x) = _
  simp_rw [sub_mul]
  rw [integral_sub (change_product (integrable_Z 1 t) _ _) (change_product (integrable_Z 0 t) _ _),
    h₀,sub_zero,H,href]
  rfl

/-- At depth zero every block starts at the unit density, so its variance
is exactly the energy excess at the block endpoint. -/
theorem change_from_zero_variance (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, (Z n t x-Z 0 t x)^2) = energy n t - 1 := by
  have h (x : ℝ) : (Z n t x-Z 0 t x)^2 = (Z n t x)^2 - 2*Z n t x + Z 0 t x := by
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · simp [Z,hx]; ring
    · have hz := le_antisymm (le_of_not_gt (fun h => hx (Z_pos_subset n ht h))) (Z_nonneg n t x)
      simp [hz,Z,hx]
  simp_rw [h]
  have hi : Integrable (fun x => Z n t x^2 - 2*Z n t x) :=
    (integrable_Z_sq n t).sub ((integrable_Z n t).const_mul 2)
  rw [integral_add hi (integrable_Z 0 t),
    integral_sub (integrable_Z_sq _ _) ((integrable_Z n t).const_mul _), integral_const_mul,
    integral_Z, integral_Z]
  unfold energy
  ring

theorem signedCovariance_zero_zero {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    signedCovariance 0 0 t = 2*tilt t := by
  unfold signedCovariance signedChange
  simp only [← sq, Nat.zero_add]
  rw [change_from_zero_variance 1 (by linarith)]
  have h := energyIncrement_zero hl hu
  rw [energyIncrement,energy_zero] at h
  change _ = 2*((t-1/2)/(1+t))
  linarith only [h]

/-- Finite, exact identity (3), including depth zero and coincident words. -/
theorem signedCovariance_decomposition (i d : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    signedCovariance i (i+d) t = signedAncestor d t +
      (1/2:ℝ)*∑ l ∈ Finset.range i, signedEndpointPair l (l+d) t := by
  induction i with
  | zero =>
    simp only [Nat.zero_add,Finset.range_zero,Finset.sum_empty,mul_zero,add_zero]
    cases d with
    | zero => exact signedCovariance_zero_zero hl hu
    | succ d => exact signedCovariance_zero_succ _ hl hu
  | succ i ih =>
    rw [Nat.succ_add, signedCovariance_succ _ _ hl hu, ih, Finset.sum_range_succ]
    ring

/-- The third estimate in block-variance (4), with normalized dh/a and the
explicit absolute constant inherited from the finite pair estimate. -/
theorem changeShell_energy_bound (k : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/4) :
    (∫ t in (1/2+a)..(1/2+2*a), energy k t)/a ≤ 1+1568*(k:ℝ)*a := by
  have h := shell_energy_bound k (2*a) (by linarith) (by linarith)
  rw [show 2*a/2=a by ring] at h
  apply (div_le_iff₀ ha).mpr
  linarith only [h]

end Favard
