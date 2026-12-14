import Favard.BlockVarianceDelay

/-! Pointwise weighted variance with the actual signed block difference and spatial cutoff. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal
namespace Favard
set_option maxHeartbeats 1000000

def blockCountChange (j k : ℕ) (t x : ℝ) : ℝ := Z k t x-Z j t x

def blockChangeMoment (j k : ℕ) (t : ℝ) := ∫ x, blockCountChange j k t x ^2

theorem blockCountChange_abs (j k : ℕ) (t x : ℝ) :
    |blockCountChange j k t x| ≤ (4:ℝ)^k+4^j :=
  (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg (Z_nonneg _ _ _)]; exact Z_le_pow _ _ _)
    (by rw [abs_of_nonneg (Z_nonneg _ _ _)]; exact Z_le_pow _ _ _))

theorem integrable_blockCountChange (j k : ℕ) (t : ℝ) : Integrable (blockCountChange j k t) :=
  (integrable_Z k t).sub (integrable_Z j t)

theorem integrable_blockChangeSq (j k : ℕ) (t : ℝ) : Integrable (fun x => blockCountChange j k t x^2) := by
  simp only [sq]
  exact (integrable_blockCountChange _ _ _).mul_bdd (integrable_blockCountChange _ _ _).aestronglyMeasurable
    (Eventually.of_forall (blockCountChange_abs j k t))

theorem block_young_scalar (f g θ : ℝ) (hθ : 0<θ) :
    |f*g| ≤ (θ*f^2+θ⁻¹*g^2)/2 := by
  rw [abs_mul, ← sq_abs f, ← sq_abs g,le_div_iff₀ (by norm_num)]
  apply (mul_le_mul_iff_right₀ hθ).mp
  rw [mul_add,← mul_assoc θ θ⁻¹, mul_inv_cancel₀ hθ.ne', one_mul]
  nlinarith only [sq_nonneg (θ*|f|-|g|)]

theorem blockIntegral_young {f g : ℝ → ℝ} (hf : Integrable (fun x => f x^2))
    (hg : Integrable (fun x => g x^2)) {θ : ℝ} (hθ : 0<θ) :
    (∫ x, |f x*g x|) ≤ (θ*(∫ x, f x^2)+θ⁻¹*(∫ x,g x^2))/2 := by
  let F (x : ℝ) := (θ*f x^2+θ⁻¹*g x^2)/2
  have hi : Integrable F := ((hf.const_mul θ).add (hg.const_mul θ⁻¹)).div_const 2
  have hn : ∀ᵐ x : ℝ, 0 ≤ |f x * g x| := Eventually.of_forall fun _ => abs_nonneg _
  have hb : ∀ᵐ x : ℝ, |f x*g x| ≤ F x := Eventually.of_forall fun x => block_young_scalar _ _ _ hθ
  have hm := integral_mono_of_nonneg (f := fun x => |f x*g x|) (g := F) hn hi hb
  dsimp only [F] at hm
  rw [integral_div,integral_add (hf.const_mul θ) (hg.const_mul θ⁻¹),integral_const_mul,integral_const_mul] at hm
  exact hm

end Favard
