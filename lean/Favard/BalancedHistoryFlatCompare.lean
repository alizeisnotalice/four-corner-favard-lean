import Favard.BalancedHistoryTransfer
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Propagate a flat step subsolution through arbitrary grid-law prefixes. -/
noncomputable section
open Set MeasureTheory Finset
namespace Favard.BalancedSchedule

theorem tiltTransfer_ae_mono (u : ℝ) (h : ℤ) {f g : ℝ → ℝ}
    (hfg : ∀ᵐ x ∂volume, f x ≤ g x) :
    ∀ᵐ x ∂volume, tiltTransfer u h f x ≤ tiltTransfer u h g x := by
  have hshift (i j : Fin 3) :
      QuasiMeasurePreserving (fun x : ℝ => 4*x+tiltShift u i j) volume volume := by
    let s := tiltShift u i j
    have ha := (measurePreserving_add_right (volume : Measure ℝ) s).quasiMeasurePreserving
    have hm := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (r:=4) (by norm_num)
    change QuasiMeasurePreserving ((fun x : ℝ => x+s) ∘ (fun x : ℝ => 4*x)) volume volume
    simpa only [smul_eq_mul] using ha.comp hm
  have he (i j : Fin 3) :
      ∀ᵐ x ∂volume, f (4*x+tiltShift u i j) ≤ g (4*x+tiltShift u i j) :=
    (hshift i j).ae (p:=fun y : ℝ => f y ≤ g y) hfg
  have hh : ∀ᵐ x ∂volume, ∀ i j : Fin 3, f (4*x+tiltShift u i j) ≤ g (4*x+tiltShift u i j) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (he i)
  filter_upwards [hh] with x hx
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hx i j) (by positivity [tiltMass_pos h i j])

def flatRatio (h : ℤ) : ℝ := (1/2:ℝ)^((h:ℝ)/192)/tiltZ h

theorem flatRatio_pos (h : ℤ) : 0 < flatRatio h := by
  unfold flatRatio
  exact div_pos (by positivity) (tiltZ_pos _)

theorem tiltTransfer_ge_flat (u : ℝ) {h : ℤ} (hh : 0 ≤ h)
    {f : ℝ → ℝ} (hf : 0 ≤ f) (x : ℝ) :
    flatRatio h*tiltTransfer u 0 f x ≤ tiltTransfer u h f x := by
  simp only [tiltTransfer,mul_sum,tiltMass_zero]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have hn : 0 ≤ f (4*x+tiltShift u i j) := hf _
  calc
    _ = (flatRatio h*baseMass i j)*(4*f (4*x+tiltShift u i j)) := by ring
    _ ≤ tiltMass h i j*(4*f (4*x+tiltShift u i j)) :=
      mul_le_mul_of_nonneg_right (tiltMass_ge_flat hh i j) (by positivity)
    _ = _ := by ring

theorem continuous_tiltTransfer (u : ℝ) (h : ℤ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (tiltTransfer u h f) := by
  unfold tiltTransfer
  fun_prop

theorem continuous_run (u : ℝ) (P : List ℤ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (run u P f) := by
  induction P with
  | nil => exact hf
  | cons h P ih => exact continuous_tiltTransfer _ _ ih

def flatLowerWeight (eta : ℝ) (h : ℤ) : ℝ := flatRatio h*Real.exp (-eta)

theorem flatLowerWeight_pos (eta : ℝ) (h : ℤ) : 0 < flatLowerWeight eta h :=
  mul_pos (flatRatio_pos _) (Real.exp_pos _)

theorem run_flat_lower_ae {u eta tau : ℝ} {g f : ℝ → ℝ} (htau : 0 ≤ tau) (hg : 0 ≤ g)
    (hfg : ∀ᵐ x ∂volume, tau*g x ≤ f x)
    (hflat : ∀ᵐ x ∂volume, Real.exp (-eta)*g x ≤ tiltTransfer u 0 g x)
    {P : List ℤ} (hP : ∀ h ∈ P, 0 ≤ h) :
    ∀ᵐ x ∂volume, (tau*(P.map (flatLowerWeight eta)).prod)*g x ≤ run u P f x := by
  induction P with
  | nil => simpa [run] using hfg
  | cons h P ih =>
    have htail := ih fun j hj => hP j (List.mem_cons_of_mem _ hj)
    let L := (P.map (flatLowerWeight eta)).prod
    have hL : 0 ≤ L := by
      apply List.prod_nonneg
      intro x hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      exact (flatLowerWeight_pos _ _).le
    have hmono := tiltTransfer_ae_mono u h htail
    filter_upwards [hmono,hflat] with x hx hf
    change tiltTransfer u h (fun y => (tau*L)*g y) x ≤ tiltTransfer u h (run u P f) x at hx
    rw [tiltTransfer_smul] at hx
    have hg' := (mul_le_mul_of_nonneg_left hf (flatRatio_pos h).le).trans
      (tiltTransfer_ge_flat u (hP h List.mem_cons_self) hg x)
    simp only [List.map_cons,List.prod_cons,run]
    change (tau*(flatLowerWeight eta h*L))*g x ≤ tiltTransfer u h (run u P f) x
    unfold flatLowerWeight
    calc
      _ = (tau*L)*(flatRatio h*(Real.exp (-eta)*g x)) := by ring
      _ ≤ (tau*L)*tiltTransfer u h g x := mul_le_mul_of_nonneg_left hg' (mul_nonneg htau hL)
      _ ≤ _ := hx

/-- Interior lower comparison after propagation of an almost-everywhere flat
inequality. The terminal rate is continuous, allowing evaluation on every orbit. -/
theorem run_flat_lower_on_open {u eta tau sigma : ℝ} {U : Set ℝ} (hU : IsOpen U)
    {g f : ℝ → ℝ} (htau : 0 ≤ tau) (hg : 0 ≤ g) (hf : Continuous f)
    (hfg : ∀ᵐ x ∂volume, tau*g x ≤ f x)
    (hflat : ∀ᵐ x ∂volume, Real.exp (-eta)*g x ≤ tiltTransfer u 0 g x)
    (hInterior : ∀ x ∈ U, sigma ≤ g x)
    {P : List ℤ} (hP : ∀ h ∈ P, 0 ≤ h) :
    ∀ x ∈ U, (tau*(P.map (flatLowerWeight eta)).prod)*sigma ≤ run u P f x := by
  let L := tau*(P.map (flatLowerWeight eta)).prod
  have hL : 0 ≤ L := by
    apply mul_nonneg htau
    apply List.prod_nonneg
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact (flatLowerWeight_pos _ _).le
  have hr := run_flat_lower_ae htau hg hfg hflat hP
  have hAE : (fun x => min (L*sigma) (run u P f x)) =ᵐ[volume.restrict U] fun _ => L*sigma := by
    filter_upwards [ae_restrict_of_ae (s:=U) hr,ae_restrict_mem (μ:=volume) hU.measurableSet] with x hx hxU
    exact min_eq_left ((mul_le_mul_of_nonneg_left (hInterior x hxU) hL).trans hx)
  have hEq := Measure.eqOn_open_of_ae_eq (μ:=volume) hAE hU
    (continuous_const.min (continuous_run u P hf)).continuousOn continuousOn_const
  intro x hx
  exact min_eq_left_iff.mp (hEq hx)

end Favard.BalancedSchedule
