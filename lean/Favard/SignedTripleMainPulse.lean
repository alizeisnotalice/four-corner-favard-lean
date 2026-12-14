import Favard.TriplePatternsIntegral
import Favard.SignedSpectrum

/-! The lifted signed and positive pulses in the actual four-copy model. -/
noncomputable section
open MeasureTheory Set Filter
namespace Favard.SignedTripleMain
open TripleGeometry TriplePatterns

def copy (n : ℕ) (t : ℝ) (F : ℝ → ℝ) : ℝ → ℝ := (fourCopies t)^[n] F

def pulse (e : Bool) (n : ℕ) (t : ℝ) : ℝ → ℝ := copy n t (signedResidualPulse e (tilt t))

theorem copy_succ (n : ℕ) (t : ℝ) (F : ℝ → ℝ) :
    copy (n+1) t F = fourCopies t (copy n t F) := Function.iterate_succ_apply' ..

theorem pulse_succ (e : Bool) (n : ℕ) (t : ℝ) :
    pulse e (n+1) t = fourCopies t (pulse e n t) := copy_succ ..

theorem pulse_add (e : Bool) (n l : ℕ) (t : ℝ) :
    pulse e (l+n) t = copy n t (pulse e l t) := by
  unfold pulse copy
  rw [Nat.add_comm, Function.iterate_add_apply]

theorem slope_tilt_eq (z : ℝ) (hz : z ∈ Icc (1/3:ℝ) (1/2)) :
    tilt (bandSlope z) = (3*z-1)/2 := by
  have h := (slope_facts hz).2.2
  have hd : 0 < 1+bandSlope z := by linarith [(slope_facts hz).1]
  unfold normShift at h
  have h' := (div_eq_iff hd.ne').1 h
  unfold tilt
  apply (div_eq_iff hd.ne').2
  nlinarith only [h']

private theorem tilt_band {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) : tilt t ∈ Icc (0:ℝ) (1/4) := by
  have h : 0 < 1+t := by linarith
  exact ⟨div_nonneg (by linarith) h.le, (div_le_iff₀ h).2 (by linarith)⟩

private theorem base_majorant_zero_one {p : ℝ} (hU : p ≤ 1/4) (x : ℝ) :
    signedResidualPulse true p x = 0 ∨ signedResidualPulse true p x = 1 := by
  have hab : ¬(x ∈ Ioc (1/2-p/2) (1/2+p/2) ∧ x ∈ Ioc (1/4) (1/4+p/2)) := by
    rintro ⟨ha,hb⟩
    linarith [ha.1,hb.2]
  have hac : ¬(x ∈ Ioc (1/2-p/2) (1/2+p/2) ∧ x ∈ Ioc (3/4-p/2) (3/4)) := by
    rintro ⟨ha,hc⟩
    linarith [ha.2,hc.1]
  have hbc : ¬(x ∈ Ioc (1/4) (1/4+p/2) ∧ x ∈ Ioc (3/4-p/2) (3/4)) := by
    rintro ⟨hb,hc⟩
    linarith [hb.2,hc.1]
  by_cases ha : x ∈ Ioc (1/2-p/2) (1/2+p/2)
  · have hb : x ∉ Ioc (1/4) (1/4+p/2) := fun h => hab ⟨ha,h⟩
    have hc : x ∉ Ioc (3/4-p/2) (3/4) := fun h => hac ⟨ha,h⟩
    simp only [signedResidualPulse, birthPulse, deathPulse, changeBand, indicator_of_mem ha,
      indicator_of_notMem hb, indicator_of_notMem hc]
    norm_num
  · by_cases hb : x ∈ Ioc (1/4) (1/4+p/2)
    · have hc : x ∉ Ioc (3/4-p/2) (3/4) := fun h => hbc ⟨hb,h⟩
      simp only [signedResidualPulse, birthPulse, deathPulse, changeBand, indicator_of_notMem ha,
        indicator_of_mem hb, indicator_of_notMem hc]
      norm_num
    · by_cases hc : x ∈ Ioc (3/4-p/2) (3/4)
      · simp only [signedResidualPulse, birthPulse, deathPulse, changeBand, indicator_of_notMem ha,
          indicator_of_notMem hb, indicator_of_mem hc]
        norm_num
      · simp only [signedResidualPulse, birthPulse, deathPulse, changeBand, indicator_of_notMem ha,
          indicator_of_notMem hb, indicator_of_notMem hc]
        norm_num

theorem pulse_nonneg_and_abs_le (n : ℕ) (t x : ℝ) :
    0 ≤ pulse true n t x ∧ |pulse false n t x| ≤ pulse true n t x := by
  induction n generalizing x with
  | zero =>
    have h := signedResidualPulse_abs_le false (tilt t) x
    exact ⟨(abs_nonneg _).trans h,h⟩
  | succ n ih =>
    obtain ⟨h₀,h₀'⟩ := ih (4*x)
    obtain ⟨h₁,h₁'⟩ := ih (4*x-normShift t)
    obtain ⟨h₂,h₂'⟩ := ih (4*x-(3-normShift t))
    obtain ⟨h₃,h₃'⟩ := ih (4*x-3)
    simp only [pulse_succ, fourCopies]
    refine ⟨by linarith only [h₀,h₁,h₂,h₃], abs_le.mpr ?_⟩
    have a := abs_le.mp h₀'
    have b := abs_le.mp h₁'
    have c := abs_le.mp h₂'
    have d := abs_le.mp h₃'
    constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2]

theorem abs_pulse_le (e : Bool) (n : ℕ) (t x : ℝ) :
    |pulse e n t x| ≤ pulse true n t x := by
  obtain ⟨h,h'⟩ := pulse_nonneg_and_abs_le n t x
  cases e
  · exact h'
  · rw [abs_of_nonneg h]

theorem pulse_majorant_le_Z {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) (n : ℕ) (x : ℝ) :
    pulse true n t x ≤ Z n t x := by
  induction n generalizing x with
  | zero =>
    change signedResidualPulse true (tilt t) x ≤ Z 0 t x
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · simp only [Z, indicator_of_mem hx]
      rcases base_majorant_zero_one (tilt_band hl hu).2 x with h|h
      · exact h.trans_le zero_le_one
      · exact h.le
    · rw [signedResidualPulse_off true (tilt_band hl hu).2 hx]
      exact Z_nonneg ..
  | succ n ih =>
    simp only [pulse_succ,Z_succ,fourCopies]
    linarith only [ih (4*x),ih (4*x-normShift t),ih (4*x-(3-normShift t)),ih (4*x-3)]

theorem pulse_majorant_nat {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) (n : ℕ) (x : ℝ) :
    ∃ m : ℕ, pulse true n t x = m := by
  induction n generalizing x with
  | zero =>
    change ∃ m : ℕ, signedResidualPulse true (tilt t) x = m
    rcases base_majorant_zero_one (tilt_band hl hu).2 x with h|h
    · exact ⟨0,by simpa using h⟩
    · exact ⟨1,by simpa using h⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih (4*x)
    obtain ⟨b,hb⟩ := ih (4*x-normShift t)
    obtain ⟨c,hc⟩ := ih (4*x-(3-normShift t))
    obtain ⟨d,hd⟩ := ih (4*x-3)
    exact ⟨a+b+c+d,by simp only [pulse_succ,fourCopies,ha,hb,hc,hd,Nat.cast_add]⟩

theorem pulse_majorant_eq (n : ℕ) (t : ℝ) (x : ℝ) :
    pulse true n t x = changeBirths n t x+changeDeaths n t x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [pulse_succ,show changeBirths (n+1) t = fourCopies t (changeBirths n t) from copy_succ ..,
      show changeDeaths (n+1) t = fourCopies t (changeDeaths n t) from copy_succ ..,fourCopies,ih]
    ring

theorem pulse_signed_eq (n : ℕ) {t : ℝ} (hl : 1/2 ≤ t) :
    signedChange n t =ᵐ[volume] pulse false n t := by
  refine (signedChange_eq_births_sub_deaths n hl).trans (ae_of_all _ fun x => ?_)
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [pulse_succ,show changeBirths (n+1) t = fourCopies t (changeBirths n t) from copy_succ ..,
      show changeDeaths (n+1) t = fourCopies t (changeDeaths n t) from copy_succ ..,fourCopies,← ih]
    ring

theorem pulse_off {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) (e : Bool) (n : ℕ)
    {x : ℝ} (hx : x ∉ Icc (0:ℝ) 1) : pulse e n t x = 0 := by
  have ht : 0 ≤ t := by linarith
  have hz : Z n t x = 0 :=
    le_antisymm (le_of_not_gt fun hp => hx (Z_pos_subset n ht hp)) (Z_nonneg ..)
  exact abs_eq_zero.mp (le_antisymm
    ((abs_pulse_le e n t x).trans ((pulse_majorant_le_Z hl hu n x).trans_eq hz)) (abs_nonneg _))

theorem measurable_signedPulse_joint (e : Bool) :
    Measurable (fun p : ℝ × ℝ => signedResidualPulse e p.1 p.2) := by
  have hm (u v : ℝ → ℝ) (hu : Measurable u) (hv : Measurable v) :
      Measurable (fun p : ℝ × ℝ => changeBand (u p.1) (v p.1) p.2) := by
    change Measurable ({p : ℝ × ℝ | u p.1 < p.2 ∧ p.2 ≤ v p.1}.indicator (fun _ => (1:ℝ)))
    exact measurable_const.indicator
      ((measurableSet_lt (hu.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hv.comp measurable_fst)))
  have hB : Measurable (fun p : ℝ × ℝ => birthPulse p.1 p.2) :=
    hm (fun p => 1/2-p/2) (fun p => 1/2+p/2) (by fun_prop) (by fun_prop)
  have hD : Measurable (fun p : ℝ × ℝ => deathPulse p.1 p.2) :=
    (hm (fun _ => 1/4) (fun p => 1/4+p/2) (by fun_prop) (by fun_prop)).add
      (hm (fun p => 3/4-p/2) (fun _ => 3/4) (by fun_prop) (by fun_prop))
  cases e
  · exact hB.sub hD
  · exact hB.add hD

theorem measurable_pulse_joint (e : Bool) (n : ℕ) :
    Measurable (fun p : ℝ × ℝ => pulse e n p.1 p.2) := by
  induction n with
  | zero =>
    have ht : Measurable tilt := by unfold tilt; fun_prop
    have h : Measurable (fun p : ℝ × ℝ => (tilt p.1,p.2)) :=
      (ht.comp measurable_fst).prodMk measurable_snd
    change Measurable (fun p : ℝ × ℝ => signedResidualPulse e (tilt p.1) p.2)
    simpa only [Function.comp_def] using (measurable_signedPulse_joint e).comp h
  | succ n ih =>
    have h (a : ℝ → ℝ) (ha : Measurable a) :
        Measurable (fun p : ℝ × ℝ => pulse e n p.1 (4*p.2-a p.1)) := by
      have hk : Measurable (fun p : ℝ × ℝ => 4*p.2-a p.1) :=
        (measurable_snd.const_mul _).sub (ha.comp measurable_fst)
      simpa only [Function.comp_def] using ih.comp (measurable_fst.prodMk hk)
    have hShift : Measurable normShift := by unfold normShift; fun_prop
    simp only [pulse_succ,fourCopies]
    have hzero : Measurable (fun p : ℝ × ℝ => pulse e n p.1 (4*p.2)) := by
      simpa only [sub_zero] using h (fun _ => 0) measurable_const
    exact (((hzero.add (h normShift hShift)).add
      (h (fun x => 3-normShift x) (measurable_const.sub hShift))).add (h (fun _ => 3) measurable_const))

theorem integrable_copy (n : ℕ) {t : ℝ} {F : ℝ → ℝ} (hF : Integrable F) :
    Integrable (copy n t F) ∧ (∫ x, copy n t F x) = ∫ x, F x := by
  induction n with
  | zero => exact ⟨hF,rfl⟩
  | succ n ih =>
    simpa only [copy_succ] using ⟨integrable_fourCopies ih.1 t,(integral_fourCopies ih.1 t).trans ih.2⟩

theorem integrable_pulse (e : Bool) (n : ℕ) (t : ℝ) : Integrable (pulse e n t) :=
  (integrable_copy n (signedResidualPulse_integrable e (tilt t))).1

theorem pulse_mass (n : ℕ) {t : ℝ} (hl : 1/2 ≤ t) :
    (∫ x, pulse true n t x) = 2 * tilt t := by
  have he := (integrable_copy n (t := t) (signedResidualPulse_integrable true (tilt t))).2
  change (∫ x, pulse true n t x) = _ at he
  rw [he]
  change (∫ x, birthPulse (tilt t) x+deathPulse (tilt t) x) = _
  have h : 0 ≤ tilt t := div_nonneg (by linarith [hl]) (by linarith [hl])
  have hb : Integrable (birthPulse (tilt t)) := integrable_changeBand _ _
  have hd : Integrable (deathPulse (tilt t)) :=
    (integrable_changeBand _ _).add (integrable_changeBand _ _)
  rw [show (∫ x, birthPulse (tilt t) x+deathPulse (tilt t) x) =
      (∫ x, birthPulse (tilt t) x)+(∫ x, deathPulse (tilt t) x) from integral_add hb hd,
    integral_birthPulse h, integral_deathPulse h]
  ring

theorem integral_pulse_cube_majorant (n : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    (∫ x, |signedChange n t x|^3) ≤
      ∫ x, pulse true n t x*(pulse false n t x)^2 := by
  have heq : (fun x => |signedChange n t x|^3) =ᵐ[volume]
      fun x => |pulse false n t x|^3 := by
    filter_upwards [pulse_signed_eq n hl] with x hx
    rw [hx]
  rw [integral_congr_ae heq]
  have hp := pulse_nonneg_and_abs_le n t
  have h (x : ℝ) : |pulse false n t x|^3 ≤ pulse true n t x*(pulse false n t x)^2 := by
    calc
      _ = |pulse false n t x| * (pulse false n t x)^2 := by rw [pow_succ, sq_abs, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hp x).2 (sq_nonneg _)
  have hi (e : Bool) : AEStronglyMeasurable (pulse e n t) volume := (integrable_pulse ..).aestronglyMeasurable
  have hb (e : Bool) (x : ℝ) : ‖pulse e n t x‖ ≤ (4:ℝ)^n := by
    rw [Real.norm_eq_abs]
    exact (abs_pulse_le e n t x).trans ((pulse_majorant_le_Z hl hu n x).trans (Z_le_pow ..))
  have hI : Integrable (fun x => (pulse false n t x)^2) := by
    simpa only [pow_two] using
      (integrable_pulse false n t).mul_bdd (hi false) (ae_of_all _ (hb false))
  have hJ : Integrable (fun x => pulse true n t x*(pulse false n t x)^2) :=
    hI.bdd_mul (hi true) (ae_of_all _ (hb true))
  exact integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) hJ (ae_of_all _ h)

end Favard.SignedTripleMain
