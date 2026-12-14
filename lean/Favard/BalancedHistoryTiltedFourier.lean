import Favard.BalancedHistoryTiltedBin
import Favard.RelativeFourierMultiplier
import Favard.CorrelatedPlanarBands
import Favard.FrozenPlancherel

/-! Fourier transform of the endpoint balanced transfer with correlated digits. -/
noncomputable section
open MeasureTheory Set Finset
open scoped FourierTransform
namespace Favard.TiltedPositiveAngular

open BalancedSchedule

def endpointLaw (h : ℤ) : CorrelatedPlanar.Law := fun _ d => tiltMass h d.1 d.2

theorem endpointLaw_probability (h : ℤ) : CorrelatedPlanar.Probability (endpointLaw h) := by
  refine ⟨fun _ d => (tiltMass_pos h d.1 d.2).le, fun _ => ?_⟩
  simpa only [endpointLaw,Fintype.sum_prod_type] using tiltMass_sum h

theorem endpointLaw_collision (h : ℤ) (n : ℕ) :
    CorrelatedPlanar.collision (endpointLaw h) n = (∑ d : CorrelatedPlanar.Digit, (tiltMass h d.1 d.2)^2)^n := by
  simp only [CorrelatedPlanar.collision,endpointLaw,Finset.prod_const,Finset.card_range]

def projectedCenter (n : ℕ) (w : CorrelatedPlanar.Word n) (U : ℝ) : ℝ :=
  (U/3)*CorrelatedPlanar.center false n w + (1-U/3)*CorrelatedPlanar.center true n w

private theorem projectedCenter_snoc (n : ℕ) (w : CorrelatedPlanar.Word n)
    (d : CorrelatedPlanar.Digit) (U : ℝ) :
    projectedCenter (n+1) ((CorrelatedPlanar.snocEquiv n).symm (w,d)) U =
      projectedCenter n w U + tiltShift U d.1 d.2 / (4:ℝ)^(n+1) := by
  rcases w with ⟨a,b⟩
  rcases d with ⟨i,j⟩
  change (U/3)*diffPrefixCenter (n+1) (a,i) + (1-U/3)*diffPrefixCenter (n+1) (b,j) =
    (U/3)*diffPrefixCenter n a + (1-U/3)*diffPrefixCenter n b +
    tiltShift U i j / (4:ℝ)^(n+1)
  rw [diffPrefixCenter_succ, diffPrefixCenter_succ]
  unfold tiltShift transferStep
  rw [pow_succ, inv_pow]
  field_simp
  ring

/-- Finite weighted translated tents for the actual transfer, before any symmetry. -/
theorem run_replicate_endpoint_sum (h : ℤ) (n : ℕ) (U : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    run U (List.replicate n h) f x =
      ∑ w : CorrelatedPlanar.Word n, CorrelatedPlanar.wordWeight (endpointLaw h) n w *
        ((4:ℝ)^n * f ((4:ℝ)^n * (x + projectedCenter n w U))) := by
  induction n generalizing f with
  | zero =>
    change f x = ∑ w : Unit × Unit, 1 * (4^0 * f (4^0 * (x + projectedCenter 0 w U)))
    simp [projectedCenter,CorrelatedPlanar.center,diffPrefixCenter,diffPrefixCode]
  | succ n ih =>
    rw [List.replicate_succ', run_append, ih]
    simp only [run]
    rw [Fintype.sum_equiv (CorrelatedPlanar.snocEquiv n) _
      (fun p : CorrelatedPlanar.Word n × CorrelatedPlanar.Digit =>
        (CorrelatedPlanar.wordWeight (endpointLaw h) n p.1 * endpointLaw h n p.2) *
          ((4:ℝ)^(n+1) * f ((4:ℝ)^(n+1) *
            (x + projectedCenter (n+1) ((CorrelatedPlanar.snocEquiv n).symm p) U))))]
    · nth_rw 2 [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro w _
      rw [Fintype.sum_prod_type]
      unfold tiltTransfer
      simp only [mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [projectedCenter_snoc]
      have hs : (4:ℝ)^(n+1) * (x + (projectedCenter n w U + tiltShift U i j / (4:ℝ)^(n+1))) =
          4*((4:ℝ)^n * (x + projectedCenter n w U)) + tiltShift U i j := by
        rw [← add_assoc, mul_add, mul_div_cancel₀ _ (by positivity : (4:ℝ)^(n+1) ≠ 0), pow_succ']
        rw [mul_assoc]
      rw [hs,pow_succ']
      unfold endpointLaw
      ring
    · intro w
      rcases w with ⟨⟨a,i⟩,⟨b,j⟩⟩
      rfl

theorem run_endpoint_tent (h : ℤ) (n : ℕ) (U x : ℝ) :
    run U (List.replicate n h) tent x =
      ∑ w : CorrelatedPlanar.Word n, CorrelatedPlanar.wordWeight (endpointLaw h) n w *
        scaledTent ((4:ℝ)^n) (x + projectedCenter n w U) :=
  run_replicate_endpoint_sum h n U tent x

private theorem fourier_eq_fourierAtom (f : ℝ → ℂ) (s : ℝ) :
    𝓕 f s = ∫ x, fourierAtom x s * f x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine congrArg (fun h : ℝ → ℂ => ∫ x, h x) ?_
  funext x
  simp only [fourierAtom, phaseRate, smul_eq_mul]
  congr 2
  push_cast
  ring

private theorem fourierAtom_mul (a x s : ℝ) : fourierAtom (a*x) s = fourierAtom x (a*s) := by
  unfold fourierAtom phaseRate
  congr 1
  push_cast
  ring

private theorem integrable_shiftedTent_atom {T : ℝ} (hT : 0 < T) (s c : ℝ) :
    Integrable (fun x => fourierAtom x s * (scaledTent T (x+c) : ℂ)) := by
  have ht : Continuous tent := (continuous_const.sub continuous_id.abs).max continuous_const
  have hc : Continuous (fun x => fourierAtom x s * (scaledTent T (x+c) : ℂ)) := by
    unfold fourierAtom phaseRate scaledTent
    fun_prop
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro
    (isCompact_Icc (a := -1/T-c) (b := 1/T-c)) ?_)
  intro x hx
  have h : 1 ≤ |T*(x+c)| := by
    rw [abs_mul, abs_of_pos hT, mul_comm]
    refine (div_le_iff₀ hT).mp (le_of_not_ge fun hh => hx ?_)
    obtain ⟨h₁,h₂⟩ := abs_le.mp hh
    exact ⟨by rw [neg_div]; linarith, by linarith⟩
  simp only [scaledTent, tent, max_eq_right (sub_nonpos.mpr h), mul_zero, Complex.ofReal_zero]

private theorem fourier_scaledTent_translate (T s c : ℝ) :
    𝓕 (fun x => (scaledTent T (x+c) : ℂ)) s =
      fourierAtom (-c) s * 𝓕 (fun x => (scaledTent T x : ℂ)) s := by
  rw [fourier_eq_fourierAtom, fourier_eq_fourierAtom, ← integral_const_mul]
  let F (x : ℝ) := fourierAtom (-c) s * (fourierAtom x s * (scaledTent T x : ℂ))
  have he (x : ℝ) : fourierAtom x s * (scaledTent T (x+c) : ℂ) = F (x+c) := by
    dsimp only [F]
    rw [← mul_assoc, ← fourierAtom_add, show -c + (x+c) = x by ring]
  simp_rw [he]
  exact integral_add_right_eq_self F c

def endpointSymbol (h : ℤ) (n : ℕ) (U s : ℝ) : ℂ :=
  CorrelatedPlanar.transform (endpointLaw h) n (-(U/3)*s) (-(1-U/3)*s) *
    (relativeTentFactor n s : ℂ)

theorem fourier_run_endpoint_tent (h : ℤ) (n : ℕ) (U s : ℝ) :
    𝓕 (fun x => (run U (List.replicate n h) tent x : ℂ)) s = endpointSymbol h n U s := by
  let T : ℝ := (4:ℝ)^n
  let c (w : CorrelatedPlanar.Word n) := projectedCenter n w U
  let p (w : CorrelatedPlanar.Word n) := (CorrelatedPlanar.wordWeight (endpointLaw h) n w : ℂ)
  let F (w : CorrelatedPlanar.Word n) (x : ℝ) := fourierAtom x s * (scaledTent T (x+c w) : ℂ)
  have hT : 0 < T := by dsimp [T]; positivity
  have hshift (w : CorrelatedPlanar.Word n) : fourierAtom (-(c w)) s =
      fourierAtom (CorrelatedPlanar.center false n w) (-(U/3)*s) *
      fourierAtom (CorrelatedPlanar.center true n w) (-(1-U/3)*s) := by
    dsimp only [c, projectedCenter]
    rw [show -((U/3)*CorrelatedPlanar.center false n w+(1-U/3)*CorrelatedPlanar.center true n w) =
      -(U/3)*CorrelatedPlanar.center false n w + -(1-U/3)*CorrelatedPlanar.center true n w by ring,
      fourierAtom_add, fourierAtom_mul, fourierAtom_mul]
  have hterm (w : CorrelatedPlanar.Word n) :
      (∫ x, F w x) = fourierAtom (-(c w)) s * (relativeTentFactor n s : ℂ) := by
    dsimp only [F]
    rw [← fourier_eq_fourierAtom,fourier_scaledTent_translate,fourier_scaledTent hT]
    simp only [relativeTentFactor, T]
    push_cast
    congr 3
  have hpoint (x : ℝ) : fourierAtom x s * (run U (List.replicate n h) tent x : ℂ) =
      ∑ w, p w * F w x := by
    rw [run_endpoint_tent]
    push_cast
    rw [mul_sum]
    apply sum_congr rfl
    intro w _
    dsimp only [p,F,T,c]
    ring
  rw [fourier_eq_fourierAtom]
  simp_rw [hpoint]
  rw [integral_finsetSum _ (fun w _ => (integrable_shiftedTent_atom hT s (c w)).const_mul (p w))]
  rw [show (∑ i, ∫ a, p i * F i a) = ∑ i, p i * (∫ a, F i a) by
    exact sum_congr rfl fun i _ => integral_const_mul _ _]
  simp_rw [hterm,hshift]
  unfold endpointSymbol CorrelatedPlanar.transform CorrelatedPlanar.Fourier
  rw [sum_mul]
  apply sum_congr rfl
  intro w _
  dsimp only [p]
  ring

end Favard.TiltedPositiveAngular
