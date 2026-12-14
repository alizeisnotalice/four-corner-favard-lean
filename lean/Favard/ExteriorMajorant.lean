import Favard.LocalizedEnergy
import Favard.OrderReduction

/-! Passing the exterior finite-rate estimate through the actual stopping bound. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace Favard

/-- Equation (3) of the order argument on a slope interval. -/
def exteriorRateBound (a b : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ W : ℝ → ℝ, IntegrableOn W (Ioc a b) ∧
    ∀ᵐ t ∂volume.restrict (Ioc a b), 0 ≤ W t ∧ ∀ j k : ℕ, j ≤ k →
      energy j t / energyIncrement k t ≤ C*(1+j+W t)

theorem limiting_exterior_bound {a b : ℝ} (ha : 1/2 < a) (hb : b ≤ 1)
    {C : ℝ} (hC : 0 < C) {W : ℝ → ℝ}
    (h : ∀ᵐ t ∂volume.restrict (Ioc a b), 0 ≤ W t ∧ ∀ j k : ℕ, j ≤ k →
      energy j t / energyIncrement k t ≤ C*(1+j+W t)) :
    ∀ᵐ t ∂volume.restrict (Ioc a b), 0 < limitingRate t ∧ ∀ j : ℕ,
      energy j t / limitingRate t ≤ C*(1+j+W t) := by
  have hsub : Ioc a b ⊆ Ioc (1/2:ℝ) 1 := Ioc_subset_Ioc ha.le hb
  filter_upwards [h,ae_restrict_mem measurableSet_Ioc,
    angular_density_convergence.2.1.filter_mono (ae_mono (Measure.restrict_mono_set volume hsub))] with t ht hs hconv
  have hlim (j : ℕ) : energy j t ≤ C*(1+j+W t)*limitingRate t := by
    apply ge_of_tendsto ((tendsto_const_nhds (x:=C*(1+(j:ℝ)+W t))).mul hconv)
    filter_upwards [eventually_ge_atTop j] with k hk
    exact (div_le_iff₀ (energyIncrement_pos k (ha.trans hs.1) (hs.2.trans hb))).mp (ht.2 j k hk)
  have h₀ := hlim 0
  have hpos : 0 < limitingRate t := by
    by_contra! hh
    have hw : 0 ≤ C*(1+(0:ℕ)+W t) := mul_nonneg hC.le (by linarith [ht.1])
    linarith only [mul_nonpos_of_nonneg_of_nonpos hw hh,energy_ge_one 0 t,h₀]
  exact ⟨hpos,fun j => (div_le_iff₀ hpos).mpr (hlim j)⟩

/-- The integrated local order estimate on a fixed interval. -/
def exteriorIntervalOrder (a b : ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 2 ≤ n →
    (n:ℝ)*(∫ t in a..b, slopeLength n t) ≤ B*Real.log n

theorem exteriorIntervalOrder_of_rate {a b : ℝ} (ha : 1/2 < a) (hab : a ≤ b)
    (hb : b ≤ 1) (h : exteriorRateBound a b) : exteriorIntervalOrder a b := by
  obtain ⟨C,hC,W,hW,h⟩ := h
  have hlim := limiting_exterior_bound ha hb hC h
  have hsub : Ioc a b ⊆ Ioc (1/2:ℝ) 1 := Ioc_subset_Ioc ha.le hb
  obtain ⟨A,hA,herr⟩ := delay_error_of_localized localized_energy_law
  let I := ∫ t in a..b, W t
  have hI : 0 ≤ I := by
    dsimp [I]; rw [intervalIntegral.integral_of_le hab]
    exact integral_nonneg_of_ae (h.mono (fun _ ht => ht.1))
  let K := 1920/Real.log 4 + 2/Real.log 2
  have hK : 0 < K := by dsimp [K]; positivity
  let B := 114688*((1+C)*(b-a)+C*I)+2*A
  have hB : 0 < B := by dsimp [B]; positivity [sub_nonneg.mpr hab]
  refine ⟨B/Real.log 2 + 114688*C*K*(b-a),by positivity [sub_nonneg.mpr hab],?_⟩
  intro n hn
  let j := delayDepth n + 1
  obtain ⟨e,hei,hes,he⟩ := herr n hn
  let H := fun t => 1+C*(1+(j:ℝ)+W t)
  have hWI : IntervalIntegrable W volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hW
  have hHI : IntervalIntegrable H volume a b := intervalIntegrable_const.add
    ((intervalIntegrable_const.add hWI).const_mul C)
  have hE := he.filter_mono (ae_mono (Measure.restrict_mono_set volume hsub))
  have hs := integrate_stopping_error (by omega : 0 < n) (by linarith : 0 ≤ a)
    hab hb hHI.1 (hei.mono_set hsub) (by
    filter_upwards [h,hlim,hE] with t ht hlt het
    refine ⟨?_,het.1,fun he₁ => stopBudget_mono (het.2 hlt.1 he₁) (add_le_add_right (hlt.2 j) 1)⟩
    dsimp [H]; positivity [ht.1])
  have her : (n:ℝ)*(∫ t in a..b, e t) ≤ A := by
    rw [intervalIntegral.integral_of_le hab]
    exact (mul_le_mul_of_nonneg_left (setIntegral_mono_set hei (he.mono (fun _ ht => ht.1))
      hsub.eventuallySubset) (Nat.cast_nonneg n)).trans hes
  have hInt : (∫ t in a..b, H t) = (1+C)*(b-a)+C*I+C*j*(b-a) := by
    dsimp [H,I]
    rw [intervalIntegral.integral_add intervalIntegrable_const ((intervalIntegrable_const.add hWI).const_mul C),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const hWI]
    simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hInt] at hs
  have hd : (j:ℝ) ≤ K*Real.log n := by
    simpa only [j,Nat.cast_add,Nat.cast_one] using delayDepth_bound hn
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ n by exact_mod_cast hn)
  have hh := mul_le_mul_of_nonneg_left hl (div_nonneg hB.le (Real.log_pos (by norm_num : (1:ℝ)<2)).le)
  rw [div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'] at hh
  dsimp [B] at hh ⊢
  linarith only [hs,her,hh,mul_le_mul_of_nonneg_left hd
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 114688) hC.le) (sub_nonneg.mpr hab))]

theorem exteriorIntervalOrder_append {a b c : ℝ} (h : exteriorIntervalOrder a b)
    (h' : exteriorIntervalOrder b c) : exteriorIntervalOrder a c := by
  obtain ⟨B,hB,h⟩ := h
  obtain ⟨B',hB',h'⟩ := h'
  refine ⟨B+B',add_pos hB hB',?_⟩
  intro n hn
  have hi (u v : ℝ) : IntervalIntegrable (slopeLength n) volume u v := (continuous_slopeLength n).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b c), mul_add, add_mul]
  exact add_le_add (h n hn) (h' n hn)

theorem order_of_exterior_rates
    (h : ∀ c : ℝ, 1/2 < c → c < 1 → exteriorRateBound c 1) : OrderStatement :=
  order_of_near_and_fixed near_tiling_shell_bound
    (fun c hc hc' => exteriorIntervalOrder_of_rate hc hc'.le le_rfl (h c hc hc'))

end Favard
