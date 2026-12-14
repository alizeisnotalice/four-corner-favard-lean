import Favard.LaplaceRecovery

/-! Backward Laplace parameters and their errors for the actual covering counts. -/
noncomputable section
open MeasureTheory Set Finset Filter Topology
namespace Favard

/-- The unnormalized Laplace transform in (6). -/
def blockG (j : ℕ) (t q : ℝ) : ℝ := ∫ x, 1 - Real.exp (-q * Z j t x)

/-- The derivative of the unnormalized transform, written as an integral. -/
def blockGFirst (j : ℕ) (t q : ℝ) : ℝ := ∫ x, Z j t x * Real.exp (-q * Z j t x)

private theorem kernel_bounds {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ 1 - Real.exp (-v) ∧ 1 - Real.exp (-v) ≤ v := by
  constructor
  · linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv)]
  · linarith [Real.add_one_le_exp (-v)]

theorem integrable_blockG (j : ℕ) (t : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun x => 1 - Real.exp (-q * Z j t x)) := by
  apply ((integrable_Z j t).const_mul q).mono'
  · exact (aestronglyMeasurable_const.sub (Real.continuous_exp.comp_aestronglyMeasurable ((integrable_Z j t).aestronglyMeasurable.const_mul (-q))))
  · filter_upwards with x
    have h := kernel_bounds (mul_nonneg hq (Z_nonneg j t x))
    simpa only [Real.norm_eq_abs, neg_mul, abs_of_nonneg h.1] using h.2

private theorem integrable_blockGFirst (j : ℕ) (t : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun x => Z j t x * Real.exp (-q * Z j t x)) := by
  have hm := (integrable_Z j t).aestronglyMeasurable
  apply (integrable_Z j t).mono' (hm.mul (Real.continuous_exp.comp_aestronglyMeasurable (hm.const_mul (-q))))
  filter_upwards with x
  change ‖Z j t x * Real.exp (-q*Z j t x)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Z_nonneg _ _ _) (Real.exp_pos _).le)]
  exact mul_le_of_le_one_right (Z_nonneg _ _ _) (Real.exp_le_one_iff.mpr (by
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (Z_nonneg _ _ _)))

/-- Pointwise parameter replacement. The bound is linear in the multiplicity,
so its spatial integral uses only mass conservation. -/
theorem blockLaplace_kernel_shift {q b x : ℝ} (hq : 0 < q) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    let s := q / (1 + b*q)
    |(1 - Real.exp (-q*x)) - (1-Real.exp (-s*x)) - b*q^2*(x*Real.exp (-q*x))|
      ≤ b^2*q^3*x := by
  let s := q / (1+b*q)
  change |(1-_) - (1-Real.exp (-s*x)) - _| ≤ _
  have hden : 0 < 1+b*q := by positivity
  have hs : 0 < s := div_pos hq hden
  have hsq : s ≤ q := (div_le_iff₀ hden).mpr (by nlinarith [mul_nonneg hb (sq_nonneg q)])
  let d := q - s
  have hd : 0 ≤ d := sub_nonneg.mpr hsq
  have hdEq : d = b*q*s := by dsimp [d,s]; field_simp; ring
  let e := Real.exp (-q*x)
  let f := Real.exp (-s*x)
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hf : 0 ≤ f := (Real.exp_pos _).le
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h₁ : d*x*e ≤ f-e := by
    have h : f = e*Real.exp (d*x) := by dsimp [e,f,d]; rw [← Real.exp_add]; congr 1; ring
    rw [h]
    nlinarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (d*x)) he]
  have h₂ : f-e ≤ d*x*f := by
    have h : e = f*Real.exp (-(d*x)) := by dsimp [e,f,d]; rw [← Real.exp_add]; congr 1; ring
    rw [h]
    nlinarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(d*x))) hf]
  have hsf : s*x*f ≤ 1 := by
    have hfexp : f*Real.exp (s*x) = 1 := by dsimp [f]; rw [← Real.exp_add]; ring_nf; simp
    nlinarith only [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (s*x)) hf, hf, hfexp]
  have hcoef : b*q^2-d = b^2*q^2*s := by
    calc
      _ = b*q*(q-s) := by rw [hdEq]; ring
      _ = b^2*q^2*s := by change b*q*d = _; rw [hdEq]; ring
  have hcost : (b*q^2-d)*(x*e) ≤ b^2*q^3*x := by
    rw [hcoef]
    calc
      _ ≤ b^2*q^2*q*(x*1) := by gcongr
      _ = _ := by ring
  have herr : (d*x)*(f-e) ≤ b^2*q^3*x := by
    calc
      _ ≤ (d*x)*(d*x*f) := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hd hx)
      _ = (b^2*q^2*s*x)*(s*x*f) := by rw [hdEq]; ring
      _ ≤ (b^2*q^2*q*x)*1 := by gcongr
      _ = _ := by ring
  change |(1-e)-(1-f)-b*q^2*(x*e)| ≤ _
  have hc0 : 0 ≤ (b*q^2-d)*(x*e) := by rw [hcoef]; positivity
  rw [abs_le]
  constructor <;> nlinarith only [h₁,h₂,hcost,herr,hc0]

theorem blockLaplace_parameter_shift (j : ℕ) (t : ℝ) {q b : ℝ} (hq : 0 < q) (hb : 0 ≤ b) :
    |blockG j t q - blockG j t (q/(1+b*q)) - b*q^2*blockGFirst j t q| ≤ b^2*q^3 := by
  let s := q/(1+b*q)
  have hs : 0 < s := by dsimp [s]; positivity
  let F := fun x => (1-Real.exp (-q*Z j t x)) - (1-Real.exp (-s*Z j t x)) -
    b*q^2*(Z j t x*Real.exp (-q*Z j t x))
  have hi : Integrable F := ((integrable_blockG j t hq.le).sub
    (integrable_blockG j t hs.le)).sub ((integrable_blockGFirst j t hq.le).const_mul _)
  have hEq : (∫ x, F x) = blockG j t q - blockG j t s - b*q^2*blockGFirst j t q := by
    dsimp [F,blockG,blockGFirst]
    have hsub : Integrable (fun x => (1-Real.exp (-q*Z j t x)) - (1-Real.exp (-s*Z j t x))) :=
      (integrable_blockG j t hq.le).sub (integrable_blockG j t hs.le)
    rw [integral_sub hsub ((integrable_blockGFirst j t hq.le).const_mul (b*q^2)), integral_sub (integrable_blockG j t hq.le)
      (integrable_blockG j t hs.le),integral_const_mul]
  change |blockG j t q - blockG j t s - _| ≤ _
  rw [← hEq, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x, ‖F x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, b^2*q^3*Z j t x := by
      apply integral_mono hi.norm ((integrable_Z j t).const_mul _)
      intro x
      exact blockLaplace_kernel_shift hq hb (Z_nonneg _ _ _)
    _ = _ := by rw [integral_const_mul,integral_Z,mul_one]

end Favard
