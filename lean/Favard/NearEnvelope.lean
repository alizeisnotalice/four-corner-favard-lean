import Favard.TentBound
import Mathlib.MeasureTheory.Function.Floor

/-! A uniform near-shell envelope from the finite transfer bounds and a geometric tail. -/

noncomputable section
open MeasureTheory
namespace Favard

/-- The depth at which the geometric tail is compared to the finite transfer lower bound. -/
def nearEnvelopeDepth (δ a W : ℝ) : ℕ := ⌈Real.log (2 + 4*W/a) / δ⌉₊

/-- A common envelope for the normalized increment and the reciprocal limiting increment. -/
def nearEnvelope (δ a W : ℝ) : ℝ :=
  2 * Real.exp (96*a*(nearEnvelopeDepth δ a W : ℝ))

/-- The constant in the squared envelope bound depends only on the decay rate. -/
def nearEnvelopeConstant (δ : ℝ) : ℝ :=
  4 * Real.exp (2 + (192/δ)*(Real.log 4+2))

/-- The explicit cutoff makes the envelope measurable in the error size. -/
theorem measurable_nearEnvelope (δ a : ℝ) : Measurable (nearEnvelope δ a) := by
  have hlog : Measurable (fun W : ℝ => Real.log (2 + 4*W/a) / δ) :=
    (Real.measurable_log.comp (show Measurable (fun W : ℝ => 2 + 4*W/a) by fun_prop)).div_const δ
  have hm : Measurable (fun W => (nearEnvelopeDepth δ a W : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (Nat.measurable_ceil.comp hlog)
  exact (Real.measurable_exp.comp (hm.const_mul (96*a))).const_mul 2

private theorem nearEnvelope_exp_ge_one (δ : ℝ) {a : ℝ} (ha : 0 ≤ a) (W : ℝ) :
    1 ≤ Real.exp (96*a*(nearEnvelopeDepth δ a W : ℝ)) :=
  Real.one_le_exp (by positivity)

/-- The choice of cutoff gives a squared envelope linear in the scaled error `a*W`. -/
theorem nearEnvelope_sq_le {δ a W : ℝ} (hδ : 0 < δ) (ha : 0 < a)
    (ha₀ : a ≤ 1/96) (haδ : a ≤ δ/192) (hW : 0 ≤ W) :
    nearEnvelope δ a W ^ 2 ≤ nearEnvelopeConstant δ * (1 + a*W) := by
  let R := 2 + 4*W/a
  let U := 1 + a*W
  let m := nearEnvelopeDepth δ a W
  have ha₁ : a ≤ 1 := ha₀.trans (by norm_num)
  have hR : 1 ≤ R := by dsimp [R]; linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hW) ha.le]
  have hU : 1 ≤ U := by dsimp [U]; linarith [mul_nonneg ha.le hW]
  have hUpos : 0 < U := by linarith
  have hRpos : 0 < R := by linarith
  have hRu : R ≤ 4*U/a^2 := by
    refine (le_div_iff₀ (sq_pos_of_pos ha)).mpr ?_
    have hmul : R*a^2 = 2*a^2 + 4*a*W := by dsimp [R]; field_simp
    rw [hmul]
    dsimp [U]
    nlinarith [mul_le_mul_of_nonneg_left ha₁ ha.le]
  have hlog := Real.log_le_log hRpos hRu
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hUpos.ne',
    Real.log_pow] at hlog
  norm_num at hlog
  have hloga : a * Real.log R ≤ Real.log 4 + 2 + a*Real.log U := by
    have h₁ := mul_le_mul_of_nonneg_right ha₁ (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4))
    have h₂ := (neg_le_abs (Real.log a * a)).trans (Real.abs_log_mul_self_lt a ha ha₁).le
    nlinarith only [mul_le_mul_of_nonneg_left hlog ha.le, h₁, h₂]
  have hm : (m:ℝ) ≤ Real.log R/δ + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hR) hδ.le)).le
  have hcoef : 192*a/δ ≤ 1 := (div_le_one hδ).mpr (by linarith)
  have hlogU : 0 ≤ Real.log U := Real.log_nonneg hU
  have hexp : 192*a*(m:ℝ) ≤ 2 + (192/δ)*(Real.log 4+2) + Real.log U := by
    calc
      _ ≤ (192*a)*(Real.log R/δ+1) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = (192/δ)*(a*Real.log R)+192*a := by ring
      _ ≤ (192/δ)*(Real.log 4+2+a*Real.log U)+2 :=
        add_le_add (mul_le_mul_of_nonneg_left hloga (by positivity)) (by linarith)
      _ = 2 + (192/δ)*(Real.log 4+2) + (192*a/δ)*Real.log U := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left hlogU hcoef)
  have hpow : (Real.exp (96*a*(m:ℝ)))^2 = Real.exp (192*a*(m:ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  calc
    nearEnvelope δ a W ^ 2 = 4 * Real.exp (192*a*(m:ℝ)) := by
      change (2 * Real.exp (96*a*(m:ℝ)))^2 = _
      rw [mul_pow, hpow]
      norm_num
    _ ≤ 4 * Real.exp (2 + (192/δ)*(Real.log 4+2) + Real.log U) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)
    _ = _ := by rw [Real.exp_add, Real.exp_log hUpos]; unfold nearEnvelopeConstant; ring

/-- On a finite-volume set, the square of the envelope is integrable whenever the error is. -/
theorem integrableOn_nearEnvelope_sq {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a)
    (ha₀ : a ≤ 1/96) (haδ : a ≤ δ/192) {S : Set ℝ} (hS : volume S ≠ ⊤)
    {W : ℝ → ℝ} (hW : IntegrableOn W S) (hW₀ : ∀ᵐ t ∂volume.restrict S, 0 ≤ W t) :
    IntegrableOn (fun t => nearEnvelope δ a (W t) ^ 2) S := by
  have hW' : Integrable W (volume.restrict S) := hW
  have h₁ : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict S) := integrableOn_const hS
  have hdom := (h₁.add (hW'.const_mul a)).const_mul (nearEnvelopeConstant δ)
  refine hdom.mono' (((measurable_nearEnvelope δ a).comp_aemeasurable hW'.aemeasurable).pow_const
    (2:ℕ)).aestronglyMeasurable ?_
  filter_upwards [hW₀] with t ht
  simpa only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (nearEnvelope δ a (W t)))] using
    nearEnvelope_sq_le hδ ha ha₀ haδ ht

private theorem exp_le_transfer_lower {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1/48) :
    Real.exp (-48*p) ≤ 1-24*p := by
  have hb : 0 < 1-24*p := by linarith
  refine (Real.le_log_iff_exp_le hb).mp ?_
  have h := Real.one_sub_inv_le_log_of_pos hb
  have hi : (1-24*p)⁻¹ ≤ 1+48*p := by
    rw [← one_div, div_le_iff₀ hb]
    nlinarith [mul_nonneg hp (show 0 ≤ 1-48*p by linarith)]
  linarith

private theorem transfer_envelope_exp {D : ℕ → ℝ} {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1/48)
    (hfinite : ∀ n, p*(1-24*p)^n ≤ D n ∧ D n ≤ p*(1+24*p)^n) (n : ℕ) :
    p * Real.exp ((n:ℝ)*(-48*p)) ≤ D n ∧ D n ≤ p * Real.exp ((n:ℝ)*(24*p)) := by
  rw [Real.exp_nat_mul, Real.exp_nat_mul]
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_transfer_lower hp hp₁) n) hp).trans (hfinite n).1
  · exact (hfinite n).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (24*p)]) n) hp)

private theorem nearEnvelope_tail_le {δ a p W : ℝ} (hδ : 0 < δ) (ha : 0 < a)
    (haδ : a ≤ δ/192) (hp : a/2 ≤ p) (hW : 0 ≤ W) :
    let m := nearEnvelopeDepth δ a W
    W * Real.exp (-2*δ*(m:ℝ)) ≤ p / (2 * Real.exp (96*a*(m:ℝ))) := by
  let R := 2 + 4*W/a
  let m := nearEnvelopeDepth δ a W
  have hp₀ : 0 < p := by linarith
  have hR : 0 < R := by dsimp [R]; positivity
  have hm : Real.log R ≤ δ*(m:ℝ) := by
    have h := (div_le_iff₀ hδ).mp (Nat.le_ceil (Real.log R/δ))
    simpa only [m, nearEnvelopeDepth, R, mul_comm] using h
  have hRexp := (Real.log_le_iff_le_exp hR).mp hm
  have hWp : W ≤ (p/2)*R := by
    calc
      W = (a/4)*(4*W/a) := by field_simp
      _ ≤ (p/2)*(4*W/a) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (p/2)*R := mul_le_mul_of_nonneg_left (by dsimp [R]; linarith) (by positivity)
  have hWexp := hWp.trans (mul_le_mul_of_nonneg_left hRexp (by positivity : 0 ≤ p/2))
  have hδa : 96*a ≤ δ := by linarith
  change W * Real.exp (-2*δ*(m:ℝ)) ≤ _
  calc
    _ ≤ ((p/2)*Real.exp (δ*(m:ℝ))) * Real.exp (-2*δ*(m:ℝ)) :=
      mul_le_mul_of_nonneg_right hWexp (Real.exp_pos _).le
    _ = (p/2) * Real.exp (-δ*(m:ℝ)) := by
      rw [mul_assoc, ← Real.exp_add, show δ*(m:ℝ)+(-2*δ*(m:ℝ)) = -δ*(m:ℝ) by ring]
    _ ≤ (p/2) * Real.exp (-(96*a)*(m:ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hδa) (Nat.cast_nonneg m))) (by positivity)
    _ = _ := by rw [show -(96*a)*(m:ℝ) = -(96*a*(m:ℝ)) by ring, Real.exp_neg]; ring

/-- The scalar near-shell bound, uniform over the finite depths and the limit. -/
theorem nearEnvelope_bounds {D : ℕ → ℝ} {limit θ a p W : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (ha : 0 < a) (ha₀ : a ≤ 1/96)
    (haδ : a ≤ (-Real.log θ/2)/192) (hp₀ : a/2 ≤ p) (hp₁ : p ≤ 2*a) (hW : 0 ≤ W)
    (hfinite : ∀ n, p*(1-24*p)^n ≤ D n ∧ D n ≤ p*(1+24*p)^n)
    (htail : ∀ m j, m ≤ j → |D j-D m| ≤ W*θ^m)
    (hlimit : ∀ m, |limit-D m| ≤ W*θ^m) :
    let δ := -Real.log θ/2
    let M := nearEnvelope δ a W
    1 ≤ M ∧ 0 < limit ∧ (∀ j, D j/p ≤ M) ∧ p/limit ≤ M ∧
      M^2 ≤ nearEnvelopeConstant δ * (1+a*W) := by
  let δ := -Real.log θ/2
  let m := nearEnvelopeDepth δ a W
  let B := Real.exp (96*a*(m:ℝ))
  have hδ : 0 < δ := div_pos (neg_pos.mpr (Real.log_neg hθ₀ hθ₁)) (by norm_num)
  have hp : 0 < p := by linarith
  have hp48 : p ≤ 1/48 := by linarith
  have hB : 1 ≤ B := nearEnvelope_exp_ge_one δ ha.le W
  have hBpos : 0 < B := by linarith
  have hB2pos : 0 < 2*B := by positivity
  have hrate : θ^m = Real.exp (-2*δ*(m:ℝ)) := by
    rw [← Real.exp_log hθ₀, ← Real.exp_nat_mul]
    congr 1
    dsimp [δ]
    ring
  have hsmall : W*θ^m ≤ p/(2*B) := by
    rw [hrate]
    exact nearEnvelope_tail_le hδ ha haδ hp₀ hW
  have hupper (j : ℕ) (hj : j ≤ m) : D j ≤ p*B := by
    refine (transfer_envelope_exp hp.le hp48 hfinite j).2.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hp.le
    calc
      _ ≤ (m:ℝ)*(24*p) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (show 24*p ≤ 96*a by linarith) (Nat.cast_nonneg m)]
  have hlower : p/B ≤ D m := by
    have h := (transfer_envelope_exp hp.le hp48 hfinite m).1
    refine le_trans ?_ h
    rw [show p/B = p * Real.exp (-(96*a*(m:ℝ))) by simp only [B, Real.exp_neg, div_eq_mul_inv]]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hp.le
    nlinarith [mul_le_mul_of_nonneg_left (show 48*p ≤ 96*a by linarith) (Nat.cast_nonneg m)]
  have hhalf : p/B = 2*(p/(2*B)) := by field_simp [hBpos.ne']
  have hlim : p/(2*B) ≤ limit := by
    have h := (abs_le.mp ((hlimit m).trans hsmall)).1
    linarith [hlower, hhalf]
  have hlimpos : 0 < limit := (div_pos hp hB2pos).trans_le hlim
  have hhalfUpper : p/(2*B) ≤ p*B :=
    (div_le_self hp.le (by linarith)).trans (le_mul_of_one_le_right hp.le hB)
  change 1 ≤ 2*B ∧ 0 < limit ∧ (∀ j, D j/p ≤ 2*B) ∧ p/limit ≤ 2*B ∧ _
  refine ⟨by linarith, hlimpos, ?_, ?_, nearEnvelope_sq_le hδ ha ha₀ haδ hW⟩
  · intro j
    apply (div_le_iff₀ hp).mpr
    rcases le_total j m with h | h
    · linarith [hupper j h, mul_nonneg hp.le hBpos.le]
    · have hj := (abs_le.mp ((htail m j h).trans hsmall)).2
      linarith [hupper m le_rfl, hhalfUpper]
  · apply (div_le_iff₀ hlimpos).mpr
    simpa only [mul_comm] using (div_le_iff₀ hB2pos).mp hlim

/-- Specialization to the actual finite energy increments on the slope band. -/
theorem nearEnvelope_energyIncrement {t limit θ a W : ℝ}
    (ht₀ : 1/2 ≤ t) (ht₁ : t ≤ 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (ha : 0 < a) (ha₀ : a ≤ 1/96) (haδ : a ≤ (-Real.log θ/2)/192)
    (hp₀ : a/2 ≤ (t-1/2)/(1+t)) (hp₁ : (t-1/2)/(1+t) ≤ 2*a) (hW : 0 ≤ W)
    (htail : ∀ m j, m ≤ j → |energyIncrement j t-energyIncrement m t| ≤ W*θ^m)
    (hlimit : ∀ m, |limit-energyIncrement m t| ≤ W*θ^m) :
    let p := (t-1/2)/(1+t)
    let δ := -Real.log θ/2
    let M := nearEnvelope δ a W
    1 ≤ M ∧ 0 < limit ∧ (∀ j, energyIncrement j t/p ≤ M) ∧ p/limit ≤ M ∧
      M^2 ≤ nearEnvelopeConstant δ * (1+a*W) := by
  apply nearEnvelope_bounds hθ₀ hθ₁ ha ha₀ haδ hp₀ hp₁ hW ?_ htail hlimit
  intro n
  exact energyIncrement_tent_bounds n ht₀ ht₁ (by linarith)

end Favard
