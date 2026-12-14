import Favard.SignedChange
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Birth and death intervals of a covering word, with their exact lengths. -/
noncomputable section
open MeasureTheory Set Filter
namespace Favard

def changeBand (u v : ℝ) : ℝ → ℝ := (Ioc u v).indicator (fun _ => 1)

def birthPulse (p : ℝ) : ℝ → ℝ := changeBand (1/2-p/2) (1/2+p/2)

def deathPulse (p x : ℝ) : ℝ :=
  changeBand (1/4) (1/4+p/2) x + changeBand (3/4-p/2) (3/4) x

private def jumpStep (a x : ℝ) : ℝ := if a < x then 1 else 0

private theorem band_eq_jump {a b : ℝ} (h : a ≤ b) (x : ℝ) :
    changeBand a b x = jumpStep a x-jumpStep b x := by
  rcases lt_or_ge a x with ha|ha
  · rcases lt_or_ge b x with hb|hb
    · simp [changeBand,jumpStep,mem_Ioc,ha,hb,not_le.mpr hb]
    · simp [changeBand,jumpStep,mem_Ioc,ha,hb,not_lt.mpr hb]
  · simp [changeBand,jumpStep,mem_Ioc,not_lt.mpr ha,not_lt.mpr (ha.trans h)]

private theorem affine_unit_jump (t c x : ℝ) (hx : x ≠ c/4) :
    Z 0 t (4*x-c) = jumpStep (c/4) x - jumpStep ((c+1)/4) x := by
  rw [← band_eq_jump (by linarith : c/4 ≤ (c+1)/4)]
  have he : 4*x-c ∈ Icc (0:ℝ) 1 ↔ x ∈ Ioc (c/4) ((c+1)/4) := by
    change _ ∧ _ ↔ _ ∧ _
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> (first | linarith | exact lt_of_le_of_ne (by linarith) (Ne.symm hx))
  simp only [Z,changeBand,Set.indicator,he]

theorem signedChange_zero_pulses {t : ℝ} (hl : 1/2 ≤ t) :
    signedChange 0 t =ᵐ[volume] fun x => birthPulse (tilt t) x-deathPulse (tilt t) x := by
  let p := tilt t
  have ht : 0 < 1+t := by linarith
  have hp : 0 ≤ p := div_nonneg (by linarith) ht.le
  have hs : normShift t = 1+2*p := by dsimp [normShift,p,tilt]; field_simp; ring
  filter_upwards [volume.ae_ne (0:ℝ),volume.ae_ne (normShift t/4),
    volume.ae_ne ((3-normShift t)/4),volume.ae_ne (3/4:ℝ)] with x hx h₁ h₂ h₃
  have hzero : Z 0 t x = jumpStep 0 x-jumpStep 1 x := by
    rw [← band_eq_jump zero_le_one]
    have he : x ∈ Icc (0:ℝ) 1 ↔ x ∈ Ioc (0:ℝ) 1 := by
      constructor
      · intro h
        exact ⟨lt_of_le_of_ne h.1 hx.symm,h.2⟩
      · intro h
        exact ⟨h.1.le,h.2⟩
    simp only [Z,changeBand,Set.indicator,he]
  change Z 1 t x-Z 0 t x = birthPulse p x-deathPulse p x
  have hleft := affine_unit_jump t 0 x (by simpa using hx)
  simp only [sub_zero] at hleft
  rw [Z_succ, hzero, hleft, affine_unit_jump t _ x h₁,
    affine_unit_jump t _ x h₂, affine_unit_jump t _ x h₃, hs]
  unfold birthPulse deathPulse
  rw [band_eq_jump (by linarith : 1/2-p/2 ≤ 1/2+p/2),
    band_eq_jump (by linarith : 1/4≤1/4+p/2),
    band_eq_jump (by linarith : 3/4-p/2≤3/4)]
  ring_nf

theorem integrable_changeBand (a b : ℝ) : Integrable (changeBand a b) :=
  integrable_indicator_iff measurableSet_Ioc |>.mpr (integrableOn_const measure_Ioc_lt_top.ne)

private theorem integral_changeBand {a b : ℝ} (h : a ≤ b) :
    (∫ x, changeBand a b x) = b-a := by
  rw [changeBand,integral_indicator_const _ measurableSet_Ioc,Real.volume_real_Ioc_of_le h]
  simp

theorem integral_birthPulse {p : ℝ} (h : 0 ≤ p) : (∫ x, birthPulse p x) = p := by
  rw [birthPulse,integral_changeBand (by linarith)]; ring

theorem integral_deathPulse {p : ℝ} (h : 0 ≤ p) : (∫ x, deathPulse p x) = p := by
  unfold deathPulse
  rw [integral_add (integrable_changeBand _ _) (integrable_changeBand _ _),
    integral_changeBand (by linarith),integral_changeBand (by linarith)]
  ring

/-- Number of covering prefixes whose residual belongs to the birth interval. -/
def changeBirths (k : ℕ) (t : ℝ) : ℝ → ℝ := (fourCopies t)^[k] (birthPulse (tilt t))

/-- Number of covering prefixes whose residual belongs to either death interval. -/
def changeDeaths (k : ℕ) (t : ℝ) : ℝ → ℝ := (fourCopies t)^[k] (deathPulse (tilt t))

private theorem affine_ae (c : ℝ) {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) :
    (fun x : ℝ => f (4*x-c)) =ᵐ[volume] fun x => g (4*x-c) := by
  have h₁ : QuasiMeasurePreserving (fun x : ℝ => x-c) volume volume :=
    (measurePreserving_sub_right volume c).quasiMeasurePreserving
  have h₂ := Measure.quasiMeasurePreserving_smul (E := ℝ) volume (by norm_num : (4:ℝ) ≠ 0)
  have hh : ∀ᵐ y : ℝ, f (y-c) = g (y-c) := h₁.tendsto_ae.eventually (p := fun z : ℝ => f z = g z) h
  exact h₂.tendsto_ae.eventually (p := fun y : ℝ => f (y-c) = g (y-c)) hh

theorem signedChange_eq_births_sub_deaths (k : ℕ) {t : ℝ} (hl : 1/2 ≤ t) :
    signedChange k t =ᵐ[volume] fun x => changeBirths k t x-changeDeaths k t x := by
  induction k with
  | zero => exact signedChange_zero_pulses hl
  | succ k ih =>
    filter_upwards [affine_ae 0 ih, affine_ae (normShift t) ih,
      affine_ae (3-normShift t) ih, affine_ae 3 ih] with x h₀ h₁ h₂ h₃
    simp only [sub_zero] at h₀
    rw [signedChange_succ]
    unfold changeBirths changeDeaths
    simp only [Function.iterate_succ_apply']
    change fourCopies t (signedChange k t) x = fourCopies t (changeBirths k t) x - fourCopies t (changeDeaths k t) x
    unfold fourCopies
    rw [h₀,h₁,h₂,h₃]
    ring

private theorem iterate_fourCopies_integral (k : ℕ) (t : ℝ) {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable ((fourCopies t)^[k] f) ∧ (∫ x, ((fourCopies t)^[k] f) x) = ∫ x, f x := by
  induction k with
  | zero => exact ⟨hf,rfl⟩
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact ⟨integrable_fourCopies ih.1 t,(integral_fourCopies ih.1 t).trans ih.2⟩

theorem integral_changeBirths (k : ℕ) {t : ℝ} (hl : 1/2 ≤ t) :
    (∫ x, changeBirths k t x) = tilt t :=
  (iterate_fourCopies_integral k t (integrable_changeBand _ _)).2.trans
    (integral_birthPulse (div_nonneg (by linarith) (by linarith)))

theorem integral_changeDeaths (k : ℕ) {t : ℝ} (hl : 1/2 ≤ t) :
    (∫ x, changeDeaths k t x) = tilt t :=
  (iterate_fourCopies_integral k t ((integrable_changeBand _ _).add (integrable_changeBand _ _))).2.trans
    (integral_deathPulse (div_nonneg (by linarith) (by linarith)))

end Favard
