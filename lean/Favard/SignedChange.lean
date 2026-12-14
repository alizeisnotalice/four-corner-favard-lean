import Favard.Collision
import Favard.CopyEnergy

/-! Signed changes of the actual multiplicities, in the physical slope coordinate.
The parameter of the rare-change charts is `(t-1/2)/(1+t)`. -/
noncomputable section
open MeasureTheory Set Filter
namespace Favard

def signedChange (k : ℕ) (t x : ℝ) : ℝ := Z (k+1) t x - Z k t x

theorem signedChange_succ (k : ℕ) (t : ℝ) :
    signedChange (k+1) t = fourCopies t (signedChange k t) := by
  funext x
  unfold signedChange fourCopies
  rw [Z_succ (k+1) t x, Z_succ k t x]
  ring

theorem signedChange_reflect (k : ℕ) (t x : ℝ) :
    signedChange k t (1-x) = signedChange k t x := by simp [signedChange,Z_reflect]

theorem integrable_signedChange (k : ℕ) (t : ℝ) : Integrable (signedChange k t) :=
  (integrable_Z _ _).sub (integrable_Z _ _)

theorem integral_signedChange (k : ℕ) (t : ℝ) : (∫ x, signedChange k t x) = 0 := by
  unfold signedChange
  rw [integral_sub (integrable_Z _ _) (integrable_Z _ _), integral_Z, integral_Z, sub_self]

theorem signedChange_prefix_sum (k : ℕ) (t x : ℝ) :
    signedChange k t x = ∑ i ∈ Finset.range (4^k),
      signedChange 0 t (4^k * (x-prefixStart k i t)) := by
  have h₁ := Z_prefix_expansion k 1 t x
  have h₀ := Z_prefix_expansion k 0 t x
  rw [Nat.add_comm] at h₁
  rw [Nat.zero_add] at h₀
  rw [signedChange, h₁, h₀, copySum, copySum, ← Finset.sum_sub_distrib]
  rfl

private theorem Z_off {t : ℝ} (ht : 0 ≤ t) (k : ℕ) {x : ℝ} (hx : x ∉ Icc (0:ℝ) 1) :
    Z k t x = 0 :=
  le_antisymm (le_of_not_gt fun h => hx (Z_pos_subset k ht h)) (Z_nonneg _ _ _)

theorem signedChange_off_unit {t : ℝ} (ht : 0 ≤ t) (k : ℕ) {x : ℝ}
    (hx : x ∉ Icc (0:ℝ) 1) : signedChange k t x = 0 := by
  simp [signedChange,Z_off ht _ hx]

theorem signedChange_norm_le (k : ℕ) (t x : ℝ) :
    ‖signedChange k t x‖ ≤ 4^(k+1) + 4^k := by
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> unfold signedChange <;> linarith [Z_nonneg k t x, Z_nonneg (k+1) t x,
    Z_le_pow k t x, Z_le_pow (k+1) t x, (show (0:ℝ) ≤ 4^k by positivity),
    (show (0:ℝ) ≤ 4^(k+1) by positivity)]

private theorem param_shift {t : ℝ} (ht : 1/2 ≤ t) :
    4*tilt t = 2*normShift t - 2 := by
  have h : 0 < 1+t := by linarith
  unfold tilt normShift
  field_simp
  ring

private theorem fourCopies_pair_ae {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1)
    (f g : ℝ → ℝ) (hf : ∀ x ∉ Icc (0:ℝ) 1, f x = 0)
    (hg : ∀ x ∉ Icc (0:ℝ) 1, g x = 0) :
    ∀ᵐ x : ℝ, fourCopies t f x * fourCopies t g x =
      fourCopies t (fun y => f y*g y) x +
      f (4*x-(3-normShift t))*g (4*x-normShift t) +
      g (4*x-(3-normShift t))*f (4*x-normShift t) := by
  have hp : 0 < 1+t := by linarith
  have h₁ : 1 ≤ normShift t := (le_div_iff₀ hp).mpr (by linarith)
  have h₂ : normShift t ≤ 3/2 := (div_le_iff₀ hp).mpr (by linarith)
  have off (x : ℝ) (h : x < 0 ∨ 1 < x) : x ∉ Icc (0:ℝ) 1 := by
    rintro ⟨h₁,h₂⟩
    rcases h with h|h <;> linarith
  filter_upwards [volume.ae_ne (1/4:ℝ),volume.ae_ne (3/4:ℝ)] with x hx hy
  unfold fourCopies
  rcases lt_or_gt_of_ne hx with h|h
  · have a := off (4*x-normShift t) (.inl (by linarith))
    have b := off (4*x-(3-normShift t)) (.inl (by linarith))
    have c := off (4*x-3) (.inl (by linarith))
    simp [hf _ a,hg _ a,hf _ b,hg _ b,hf _ c,hg _ c]
  have a := off (4*x) (.inr (by linarith))
  rcases lt_or_gt_of_ne hy with h'|h'
  · have b := off (4*x-3) (.inl (by linarith))
    simp only [hf _ a,hg _ a,hf _ b,hg _ b]; ring
  · have b := off (4*x-normShift t) (.inr (by linarith))
    have c := off (4*x-(3-normShift t)) (.inr (by linarith))
    simp [hf _ a,hg _ a,hf _ b,hg _ b,hf _ c,hg _ c]

private theorem integrable_affine_change (b : ℝ) (H : ℝ → ℝ) (hc : Integrable H) :
    Integrable (fun x : ℝ => H (4*x-b)) := by
  have hh : Integrable (fun x : ℝ => H (x-b)) := hc.comp_sub_right b
  exact hh.comp_mul_left' (by norm_num : (4:ℝ) ≠ 0)

set_option maxHeartbeats 700000 in
/-- Equal leading children preserve the preceding real integral. The two unequal
middle children give the same reflected endpoint integral. -/
theorem integral_fourCopies_pair {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1)
    (f g : ℝ → ℝ) (hf : ∀ x ∉ Icc (0:ℝ) 1, f x = 0)
    (hg : ∀ x ∉ Icc (0:ℝ) 1, g x = 0)
    (hfr : ∀ x, f (1-x) = f x) (hgr : ∀ x, g (1-x) = g x)
    (hi : Integrable (fun x => f x*g x))
    (hc : Integrable (fun x => f x*g (4*tilt t-x))) :
    (∫ x, fourCopies t f x * fourCopies t g x) =
      (∫ x, f x*g x) + (1/2:ℝ)*∫ x in Icc 0 (4*tilt t), f x*g (4*tilt t-x) := by
  let a := 4*tilt t
  let b := 3-normShift t
  let F := fun x => f x*g (a-x)
  let G := fun x => g x*f (a-x)
  have hss := param_shift hl
  have hxy (x : ℝ) : a-(4*x-b) = 1-(4*x-normShift t) := by dsimp [a,b]; linarith only [hss]
  have hG (x : ℝ) : G x = F (a-x) := by simp [G,F,mul_comm]
  have hGi : Integrable G := by simpa only [show G = (fun x => F (a-x)) from funext hG] using hc.comp_sub_left a
  have hGint : (∫ x, G x) = ∫ x, F x := by
    calc
      _ = ∫ x : ℝ, F (a-x) := integral_congr_ae (Eventually.of_forall hG)
      _ = _ := by rw [integral_sub_left_eq_self]
  have hFI : (∫ x in Icc 0 a, F x) = ∫ x, F x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    by_cases h : x < 0
    · simp [F,hf _ (fun h' => h.not_ge h'.1)]
    · have h' : a < x := lt_of_not_ge (fun hh => hx ⟨le_of_not_gt h,hh⟩)
      simp [F,hg _ (fun hs => (show a-x < 0 by linarith).not_ge hs.1)]
  have hsub (H : ℝ → ℝ) : (∫ x : ℝ, H (4*x-b)) = (4:ℝ)⁻¹ * ∫ x, H x := by
    rw [Measure.integral_comp_mul_left (fun y => H (y-b)) 4,integral_sub_right_eq_self]; norm_num
  have he : ∀ᵐ x : ℝ, fourCopies t f x * fourCopies t g x =
      fourCopies t (fun y => f y*g y) x + F (4*x-b) + G (4*x-b) := by
    filter_upwards [fourCopies_pair_ae hl hu f g hf hg] with x hx
    change _ = _ + f (4*x-b)*g (a-(4*x-b)) + g (4*x-b)*f (a-(4*x-b))
    rw [hxy x,hgr,hfr]
    exact hx
  change _ = _ + (1/2:ℝ)*(∫ x in Icc 0 a, F x)
  have hdF : Integrable (fun x => fourCopies t (fun y => f y*g y) x + F (4*x-b)) :=
    (integrable_fourCopies hi t).add (integrable_affine_change b F hc)
  rw [integral_congr_ae he, integral_add hdF (integrable_affine_change b G hGi),
    integral_add (integrable_fourCopies hi t) (integrable_affine_change b F hc), integral_fourCopies hi,
    hsub, hsub, hGint,hFI]
  ring

end Favard
