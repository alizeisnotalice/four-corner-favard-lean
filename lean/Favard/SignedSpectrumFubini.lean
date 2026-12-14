import Favard.SignedSpectrum
import Favard.SignedMollifierInversion
import Mathlib.MeasureTheory.Integral.Prod

/-! Two Fubini interchanges in signed-triples (8). The phase of the
inverse transform gives the negative outer frequencies. -/
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform
namespace Favard

private theorem atom_weight {H : ℝ → ℂ} (hH : Integrable H) {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) : Integrable (fun s => fourierAtom (u s) (v s)*H s) := by
  have hc : Continuous (fun s => fourierAtom (u s) (v s)) := by unfold fourierAtom phaseRate; fun_prop
  apply hH.mono (hc.aestronglyMeasurable.mul hH.aestronglyMeasurable)
  exact ae_of_all _ fun s => by change ‖fourierAtom (u s) (v s)*H s‖ ≤ ‖H s‖; simp [norm_fourierAtom]

/-- A single Fubini interchange against a true signed pulse, together with
absolute integrability of the resulting multiplier. -/
theorem signedOuter_fourier_swap (e : Bool) (p : ℝ) {k : ℝ → ℝ} (hk : Continuous k)
    {H : ℝ → ℂ} (hH : Integrable H) :
    (∫ x, (signedResidualPulse e p x : ℂ)*(∫ s, fourierAtom x (k s)*H s)) =
      ∫ s, signedPulseTransform e p (k s)*H s ∧
      Integrable (fun s => signedPulseTransform e p (k s)*H s) := by
  let P (x : ℝ) : ℂ := signedResidualPulse e p x
  let f (x s : ℝ) := fourierAtom x (k s) * (P x * H s)
  have hiP : Integrable P := (signedResidualPulse_integrable e p).ofReal
  have hprod := hiP.mul_prod hH
  have hc : Continuous (fun q : ℝ × ℝ => fourierAtom q.1 (k q.2)) := by unfold fourierAtom phaseRate; fun_prop
  have hi : Integrable (Function.uncurry f) (volume.prod volume) := by
    apply hprod.mono (hc.aestronglyMeasurable.mul hprod.aestronglyMeasurable)
    exact ae_of_all _ fun q => by simp [norm_fourierAtom]
  have hf (s : ℝ) : (∫ x, f x s) = signedPulseTransform e p (k s)*H s := by
    simp_rw [f,← mul_assoc,integral_mul_const,signedPulseTransform_formula,P]
  have hg (x : ℝ) : (∫ s, f x s) = P x*(∫ s, fourierAtom x (k s)*H s) := by
    simp_rw [f, mul_left_comm (fourierAtom x _) (P x), integral_const_mul]
  constructor
  · have h := integral_integral_swap hi
    simpa only [hf,hg,P] using h
  · have h := hi.integral_prod_right
    change Integrable (fun s => ∫ x, f x s) at h
    simpa only [hf] using h

/-- The two outer residual tests produce exactly the product of their Fourier transforms. -/
theorem signedOuter_fourier_factors (e₁ e₃ : Bool) (p : ℝ) {k l : ℝ → ℝ}
    (hk : Continuous k) (hl : Continuous l) {H : ℝ → ℂ} (hH : Integrable H) :
    (∫ x, (signedResidualPulse e₁ p x : ℂ) * (∫ y, (signedResidualPulse e₃ p y : ℂ) *
      ∫ s, fourierAtom x (k s) * (fourierAtom y (l s)*H s))) =
      ∫ s, (signedPulseTransform e₁ p (k s)*signedPulseTransform e₃ p (l s))*H s := by
  have hinner (x : ℝ) :
      (∫ y, (signedResidualPulse e₃ p y : ℂ) * ∫ s, fourierAtom x (k s) * (fourierAtom y (l s)*H s)) =
      ∫ s, fourierAtom x (k s)*(signedPulseTransform e₃ p (l s)*H s) := by
    have h := (signedOuter_fourier_swap e₃ p hl
      (atom_weight hH (u := fun _ => x) continuous_const hk)).1
    simpa only [mul_left_comm (fourierAtom _ (l _)) (fourierAtom x _),
      mul_left_comm (signedPulseTransform e₃ p _) (fourierAtom x _)] using h
  simp_rw [hinner]
  have h := (signedOuter_fourier_swap e₁ p hk (signedOuter_fourier_swap e₃ p hl hH).2).1
  simpa only [mul_assoc] using h

private theorem frozen_phase (a c x y v T s : ℝ) :
    fourierAtom (-(a*x+c*y+v)/T) s =
      fourierAtom x ((-a)*(s/T))*(fourierAtom y ((-c)*(s/T))*fourierAtom (-v/T) s) := by
  unfold fourierAtom phaseRate
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Discrete-law inversion and the two outer signed spatial tests, for the
actual interval of integration in the frozen triple. -/
theorem signedOuter_frozen_inversion {ι : Type*} [Fintype ι] (w Y : ι → ℝ)
    {F : ℝ → ℂ} (hF : Continuous F) (hI : Integrable F) (hFI : Integrable (𝓕 F))
    {T : ℝ} (hT : 0<T) (e₁ e₃ : Bool) {p : ℝ} (hp : p≤1/4) (a c v₀ : ℝ) :
    (∫ x in Icc (0:ℝ) 1, ∫ y in Icc (0:ℝ) 1,
      (signedResidualPulse e₁ p x : ℂ)*(signedResidualPulse e₃ p y : ℂ)*
      ((T:ℂ)*(∑ i, (w i:ℂ)*F (a*x+c*y+v₀-T*Y i)))) =
    ∫ s, fourierAtom (-v₀/T) s*
      (signedPulseTransform e₁ p ((-a)*(s/T))*signedPulseTransform e₃ p ((-c)*(s/T)))*
      𝓕 F (s/T)*(∑ i, (w i:ℂ)*fourierAtom (Y i) s) := by
  let lawChar (s : ℝ) := ∑ i, (w i:ℂ)*fourierAtom (Y i) s
  let H (s : ℝ) := fourierAtom (-v₀/T) s*(𝓕 F (s/T)*lawChar s)
  have hFI' : Integrable (fun s : ℝ => 𝓕 F (s/T)) := by
    simpa only [div_eq_mul_inv,mul_comm _ T⁻¹] using hFI.comp_mul_left' (R := T⁻¹) (inv_ne_zero hT.ne')
  have hH : Integrable H := by
    apply atom_weight _ continuous_const continuous_id
    have h (i : ι) := (atom_weight hFI' (u := fun _ => Y i) continuous_const continuous_id).const_mul (w i:ℂ)
    have hsum := integrable_finsetSum Finset.univ (fun i _ => h i)
    convert hsum using 1
    funext s
    dsimp only [lawChar]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by dsimp; ring
  let X (x : ℝ) := (signedResidualPulse e₁ p x : ℂ)
  let Z (y : ℝ) := (signedResidualPulse e₃ p y : ℂ)
  let U (x y : ℝ) := (T:ℂ)*∑ i, (w i:ℂ)*F (a*x+c*y+v₀-T*Y i)
  have hU (x y : ℝ) : U x y = ∫ s, fourierAtom x ((-a)*(s/T)) *
      (fourierAtom y ((-c)*(s/T))*H s) := by
    dsimp only [U]
    rw [signedFiniteLaw_fourier_inversion w Y hF hI hFI hT]
    apply integral_congr_ae
    exact ae_of_all _ fun s => by dsimp only [H,lawChar]; rw [frozen_phase a c x y v₀ T s]; ring
  have hY (x : ℝ) : (∫ y in Icc (0:ℝ) 1, X x*Z y*U x y) = X x*(∫ y, Z y*U x y) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [Z,signedResidualPulse_off e₃ hp hy])]
    simp_rw [mul_assoc,integral_const_mul]
  change (∫ x in Icc (0:ℝ) 1, ∫ y in Icc (0:ℝ) 1, X x*Z y*U x y) = _
  simp_rw [hY]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [X,signedResidualPulse_off e₁ hp hx])]
  simp_rw [hU]
  rw [show (∫ x, X x * (∫ y, Z y * ∫ s, fourierAtom x ((-a)*(s/T))*(fourierAtom y ((-c)*(s/T))*H s))) =
      ∫ s, (signedPulseTransform e₁ p ((-a)*(s/T))*signedPulseTransform e₃ p ((-c)*(s/T)))*H s from
    signedOuter_fourier_factors e₁ e₃ p (by fun_prop) (by fun_prop) hH]
  apply integral_congr_ae
  exact ae_of_all _ fun s => by dsimp only [H,lawChar]; ring

end Favard
