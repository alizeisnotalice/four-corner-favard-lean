import Favard.AngularDensity

/-! One integrable majorant for all two-depth increments, and the short-energy budget. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal
namespace Favard

/-- The pointwise sum of exponentially weighted successive variations. -/
def rateStepMajorant (θ t : ℝ) : ℝ :=
  ∑' k : ℕ, θ⁻¹^k * |energyIncrement (k+1) t - energyIncrement k t|

private theorem integrableOn_increment_band (k : ℕ) :
    IntegrableOn (energyIncrement k) (Ioc (1/2:ℝ) 1) :=
  ((continuousOn_energyIncrement k).intervalIntegrable_of_Icc (by norm_num)).1

/-- A single slope exceptional set suffices for every pair of finite depths and for the limit. -/
theorem rateMajorant_of_geometric_increment {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hstep : ∀ k : ℕ, (∫ t in Ioc (1/2:ℝ) 1, |energyIncrement (k+1) t - energyIncrement k t|) ≤ C * ρ^k) :
    let θ := (1+ρ)/2
    let W := rateStepMajorant θ
    0 < θ ∧ θ < 1 ∧ IntegrableOn W (Ioc (1/2:ℝ) 1) ∧ (∀ t, 0 ≤ W t) ∧
    ∀ᵐ t ∂volume.restrict (Ioc (1/2:ℝ) 1), ∀ m : ℕ,
      (∀ j : ℕ, m ≤ j → |energyIncrement j t - energyIncrement m t| ≤ W t * θ^m) ∧
      |limitingRate t - energyIncrement m t| ≤ W t * θ^m := by
  dsimp only
  let μ := volume.restrict (Ioc (1/2:ℝ) 1)
  let θ := (1+ρ)/2
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hθ₁ : θ < 1 := by dsimp [θ]; linarith
  let d (k : ℕ) (t : ℝ) := energyIncrement (k+1) t - energyIncrement k t
  let g (k : ℕ) (t : ℝ) := θ⁻¹^k * |d k t|
  have hn (k : ℕ) (t : ℝ) : 0 ≤ g k t := mul_nonneg (pow_nonneg (inv_nonneg.mpr hθ.le) k) (abs_nonneg _)
  have hi (k : ℕ) : Integrable (g k) μ :=
    (((integrableOn_increment_band (k+1)).sub (integrableOn_increment_band k)).abs).const_mul _
  have hratio : θ⁻¹*ρ < 1 := by
    rw [← div_eq_inv_mul]; apply (div_lt_one hθ).mpr; dsimp [θ]; linarith
  have hs : Summable fun k => ∫ t, g k t ∂μ := by
    apply Summable.of_nonneg_of_le (fun k => integral_nonneg (hn k)) _
      ((summable_geometric_of_lt_one (mul_nonneg (inv_nonneg.mpr hθ.le) hρ) hratio).mul_left C)
    intro k
    calc
      _ = θ⁻¹^k * ∫ t, |d k t| ∂μ := integral_const_mul _ _
      _ ≤ θ⁻¹^k * (C*ρ^k) := mul_le_mul_of_nonneg_left (hstep k) (pow_nonneg (inv_nonneg.mpr hθ.le) _)
      _ = _ := by rw [mul_pow]; ring
  have hm (k : ℕ) : AEMeasurable (fun t => ENNReal.ofReal (g k t)) μ := (hi k).aemeasurable.ennreal_ofReal
  have hf : (∫⁻ t, ∑' k, ENNReal.ofReal (g k t) ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hm]
    have he (k : ℕ) := ofReal_integral_eq_lintegral_ofReal (hi k) (ae_of_all μ (hn k))
    simp_rw [← he]; exact hs.tsum_ofReal_ne_top
  have hp : ∀ᵐ t ∂μ, Summable (fun k => g k t) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hf] with t ht
    simpa only [Real.coe_toNNReal _ (hn _ _)] using ENNReal.tsum_coe_ne_top_iff_summable_coe.mp ht.ne
  have hW : Integrable (rateStepMajorant θ) μ := by
    apply (integrable_toReal_of_lintegral_ne_top (AEMeasurable.tsum hm) hf).congr
    filter_upwards [hp] with t ht
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => hn i t) ht, ENNReal.toReal_ofReal (tsum_nonneg (fun i => hn i t))]; rfl
  refine ⟨hθ, hθ₁, hW, (fun t => tsum_nonneg (fun k => hn k t)), ?_⟩
  have hlim := (limitingRate_of_geometric_increment hC hρ hρ₁ hstep).2.1
  filter_upwards [hp, hlim] with t ht hconv
  intro m
  have hfinite (j : ℕ) (hmj : m ≤ j) : |energyIncrement j t - energyIncrement m t| ≤ rateStepMajorant θ t * θ^m := by
    have hsum : (∑ k ∈ Finset.Ico m j, d k t) = energyIncrement j t - energyIncrement m t := by
      rw [Finset.sum_Ico_eq_sub _ hmj]
      rw [show (∑ k ∈ Finset.range j, d k t) = _ from Finset.sum_range_sub (fun i => energyIncrement i t) j,
        show (∑ k ∈ Finset.range m, d k t) = _ from Finset.sum_range_sub (fun i => energyIncrement i t) m]
      ring
    calc
      _ = |∑ k ∈ Finset.Ico m j, d k t| := congrArg abs hsum.symm
      _ ≤ ∑ k ∈ Finset.Ico m j, |d k t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico m j, g k t * θ^m := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        calc
          _ = g k t * θ^k := by dsimp [g]; rw [inv_pow]; field_simp [hθ.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ.le hθ₁.le (Finset.mem_Ico.mp hk).1) (hn k t)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (ht.sum_le_tsum _ (fun k _ => hn k t)) (pow_nonneg hθ.le _)
  refine ⟨hfinite, le_of_tendsto ((hconv.sub_const (energyIncrement m t)).abs) ?_⟩
  exact (eventually_ge_atTop m).mono hfinite

/-- The angular integral of the second moment grows at most linearly. The same constant
bounds the `L¹` mass of both adjacent short energies after any nonnegative rescaling. -/
theorem short_energy_budget_of_geometric_increment {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hstep : ∀ k : ℕ, (∫ t in Ioc (1/2:ℝ) 1, |energyIncrement (k+1) t-energyIncrement k t|) ≤ C*ρ^k) :
    ∃ K : ℝ, 0 < K ∧ (∀ j : ℕ, (∫ t in Ioc (1/2:ℝ) 1, energy j t) ≤ K*((j:ℝ)+1)) ∧
    ∀ (s : ℕ) (L : ℝ), 0 ≤ L →
      IntegrableOn (fun t => L*(energy s t + energy (s+1) t)) (Ioc (1/2:ℝ) 1) ∧
      (∫ t in Ioc (1/2:ℝ) 1, |L*(energy s t + energy (s+1) t)|) ≤ 3*K*((s:ℝ)+1)*L := by
  let μ := volume.restrict (Ioc (1/2:ℝ) 1)
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  let θ := (1+ρ)/2
  let W := rateStepMajorant θ
  obtain ⟨_, _, hW, hW₀, htail⟩ := rateMajorant_of_geometric_increment hC hρ hρ₁ hstep
  let H (t : ℝ) := 1 + 2*(energyIncrement 0 t + W t)
  have hH : Integrable H μ := (integrable_const (1:ℝ)).add (((integrableOn_increment_band 0).add hW).const_mul 2)
  have hHe (j : ℕ) : ∀ᵐ t ∂μ, energy j t ≤ ((j:ℝ)+1)*H t := by
    filter_upwards [htail] with t ht
    have hmax (k : ℕ) : energyIncrement k t ≤ energyIncrement 0 t + W t := by
      have h := (ht 0).1 k (Nat.zero_le _)
      simp only [pow_zero, mul_one] at h
      linarith only [le_abs_self (energyIncrement k t - energyIncrement 0 t), h]
    have hh := Finset.sum_le_sum (s := Finset.range j) (fun i _ => hmax i)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hh
    rw [energy_eq_sum]; dsimp [H]
    linarith only [hh, energyIncrement_nonneg 0 t, hW₀ t, Nat.cast_nonneg (α := ℝ) j,
      show ((j:ℝ)+1)*(1+2*(energyIncrement 0 t+W t)) =
        1 + j + 2*((j:ℝ)*(energyIncrement 0 t+W t))+2*(energyIncrement 0 t+W t) by ring]
  let K := 1+|∫ t, H t ∂μ|
  have hK : 0 < K := by dsimp [K]; positivity
  have hJ (j : ℕ) : (∫ t, energy j t ∂μ) ≤ K*((j:ℝ)+1) := calc
    _ ≤ ∫ t, ((j:ℝ)+1)*H t ∂μ := integral_mono_ae (energy_intervalIntegrable j).1 (hH.const_mul _) (hHe j)
    _ ≤ _ := by
      rw [integral_const_mul, mul_comm K]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by dsimp [K]; linarith)) (by positivity)
  refine ⟨K,hK,hJ,?_⟩
  intro s L hL
  have h₁ : Integrable (energy s) μ := (energy_intervalIntegrable s).1
  have h₂ : Integrable (energy (s+1)) μ := (energy_intervalIntegrable (s+1)).1
  refine ⟨(h₁.add h₂).const_mul _, ?_⟩
  have hn (t : ℝ) : 0 ≤ L*(energy s t + energy (s+1) t) :=
    mul_nonneg hL (add_nonneg (zero_le_one.trans (energy_ge_one _ _)) (zero_le_one.trans (energy_ge_one _ _)))
  simp_rw [abs_of_nonneg (hn _)]
  rw [integral_const_mul, integral_add h₁ h₂, mul_comm L]
  refine mul_le_mul_of_nonneg_right ?_ hL
  have hsucc := hJ (s+1)
  rw [Nat.cast_add_one] at hsucc
  nlinarith only [hJ s, hsucc, mul_nonneg hK.le (Nat.cast_nonneg (α := ℝ) s)]

/-- The unconditional common majorant on the real slope band for the actual finite rates. -/
theorem angular_rate_majorant : ∃ (θ : ℝ) (W : ℝ → ℝ),
    0 < θ ∧ θ < 1 ∧ IntegrableOn W (Ioc (1/2:ℝ) 1) ∧ (∀ t, 0 ≤ W t) ∧
    ∀ᵐ t ∂volume.restrict (Ioc (1/2:ℝ) 1), ∀ m : ℕ,
      (∀ j : ℕ, m ≤ j → |energyIncrement j t - energyIncrement m t| ≤ W t * θ^m) ∧
      |limitingRate t - energyIncrement m t| ≤ W t * θ^m :=
  ⟨(1+densityRatio)/2, rateStepMajorant ((1+densityRatio)/2),
    rateMajorant_of_geometric_increment (mul_nonneg (by norm_num) variationConstant_pos.le)
      densityRatio_mem.1.le densityRatio_mem.2 slopeVariation_decay⟩

/-- The angular bounds on the total and adjacent short energies, with no analytic assumptions. -/
theorem angular_short_energy_budget :
    ∃ K : ℝ, 0 < K ∧ (∀ j : ℕ, (∫ t in Ioc (1/2:ℝ) 1, energy j t) ≤ K*((j:ℝ)+1)) ∧
    ∀ (s : ℕ) (L : ℝ), 0 ≤ L →
      IntegrableOn (fun t => L*(energy s t + energy (s+1) t)) (Ioc (1/2:ℝ) 1) ∧
      (∫ t in Ioc (1/2:ℝ) 1, |L*(energy s t + energy (s+1) t)|) ≤ 3*K*((s:ℝ)+1)*L :=
  short_energy_budget_of_geometric_increment (mul_nonneg (by norm_num) variationConstant_pos.le)
    densityRatio_mem.1.le densityRatio_mem.2 slopeVariation_decay

end Favard
