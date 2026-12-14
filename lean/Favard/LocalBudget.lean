import Favard.ConditionalTail
import Favard.LocalExponents
import Favard.RateMajorant

/-! Slope integration of the test-independent common error in the local energy law. -/

noncomputable section
open MeasureTheory Set Finset
namespace Favard

/-- The sum of the long common-prefix error and the earlier-split errors. -/
def localErrorBudget (i r : ℕ) (t : ℝ) : ℝ :=
  let s := r/2
  let l := r/8
  (4:ℝ)^s/(4:ℝ)^r*(energy s t+energy (s+1) t) + 2*|energyIncrement s t-limitingRate t| +
    ((4:ℝ)^l/(4:ℝ)^r*(energy i t+energy (i+1) t) +
      (1/2)*∑ j ∈ range (i-s), conditionalTailVariation (i-1-j-l) l (t/(1+t)))

theorem localErrorBudget_nonneg (i r : ℕ) (t : ℝ) : 0 ≤ localErrorBudget i r t := by
  have hE (j : ℕ) := zero_le_one.trans (energy_ge_one j t)
  unfold localErrorBudget
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (add_nonneg (hE _) (hE _)))
    (mul_nonneg (by norm_num) (abs_nonneg _))) (add_nonneg
    (mul_nonneg (by positivity) (add_nonneg (hE _) (hE _)))
    (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => conditionalTailVariation_nonneg _ _ _))))

private theorem integrable_conditional_slope (m l : ℕ) :
    IntegrableOn (fun t => conditionalTailVariation m l (t/(1+t))) (Ioc (1/2:ℝ) 1) := by
  have hf : ContinuousOn (fun t : ℝ => t/(1+t)) (Icc (1/2:ℝ) 1) :=
    continuousOn_id.div (continuousOn_const.add continuousOn_id) (fun t ht => show 1+t ≠ 0 from ne_of_gt (by linarith [ht.1]))
  exact (((continuous_conditionalTailVariation m l).comp_continuousOn hf).intervalIntegrable_of_Icc (by norm_num)).1

private theorem energy_pair_integrable (j : ℕ) (L : ℝ) :
    IntegrableOn (fun t => L*(energy j t+energy (j+1) t)) (Ioc (1/2:ℝ) 1) :=
  ((energy_intervalIntegrable j).1.add (energy_intervalIntegrable (j+1)).1).const_mul L

private theorem integrable_local_rate_error (j : ℕ) :
    IntegrableOn (fun t => |energyIncrement j t-limitingRate t|) (Ioc (1/2:ℝ) 1) :=
  ((((continuousOn_energyIncrement j).intervalIntegrable_of_Icc (by norm_num)).1).sub angular_density_convergence.1).abs

theorem localErrorBudget_integrable (i r : ℕ) :
    IntegrableOn (localErrorBudget i r) (Ioc (1/2:ℝ) 1) :=
  ((energy_pair_integrable _ _).add ((integrable_local_rate_error _).const_mul _)).add
    ((energy_pair_integrable _ _).add ((integrable_finsetSum _ (fun _ _ => integrable_conditional_slope _ _)).const_mul _))

private theorem four_pow_div_nat (a b : ℕ) : (4:ℝ)^a/(4:ℝ)^b = (4:ℝ)^((a:ℝ)-b) := by
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<4), Real.rpow_natCast, Real.rpow_natCast]

/-- The sum over the earlier splitting depths retains the exponentially small common factor. -/
theorem local_early_sum_slope_bound {i r : ℕ} (_hri : r ≤ i) (hr : 16 ≤ r) :
    let s := r/2
    let l := r/8
    (∫ t in Ioc (1/2:ℝ) 1, ∑ j ∈ range (i-s), conditionalTailVariation (i-1-j-l) l (t/(1+t))) ≤
      ((i:ℝ)+1)*(60+8*Real.sqrt symbolEnergyConstant)*localScaleDecay r := by
  let s := r/2
  let l := r/8
  obtain ⟨_, _, _, hscale, hgain⟩ := local_floor_losses hr
  let A := (60+8*Real.sqrt symbolEnergyConstant)*localScaleDecay r
  have hA : 0 ≤ A := by dsimp [A, localScaleDecay]; positivity
  have hterm (j : ℕ) (hj : j ∈ range (i-s)) :
      (∫ t in Ioc (1/2:ℝ) 1, conditionalTailVariation (i-1-j-l) l (t/(1+t))) ≤ A := by
    let m := i-1-j-l
    have hij := mem_range.mp hj
    have hml : l ≤ m := by dsimp [m,l,s] at *; omega
    have hls : 2*l ≤ s := by dsimp [s,l]; omega
    have hbs : s-l ≤ m := by dsimp [m]; omega
    have ham : (s:ℝ)-(l:ℝ) ≤ m := by
      have hcast : ((s-l:ℕ):ℝ) ≤ m := by exact_mod_cast hbs
      rwa [Nat.cast_sub (by omega : l ≤ s)] at hcast
    have hpow : (4:ℝ)^((l:ℝ)-(m:ℝ)) ≤ localScaleDecay r :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
        (show (l:ℝ)-m ≤ 2*l-s by linarith)).trans hscale
    calc
      _ ≤ _ := conditionalTailVariation_slope_rpow hml
      _ ≤ A := by
        dsimp [A]; linarith only [hpow, mul_le_mul_of_nonneg_left hgain (Real.sqrt_nonneg symbolEnergyConstant),
          show (60+8*Real.sqrt symbolEnergyConstant)*localScaleDecay r =
            60*localScaleDecay r+2*(Real.sqrt symbolEnergyConstant*(4*localScaleDecay r)) by ring]
  dsimp only
  rw [integral_finsetSum _ (fun _ _ => integrable_conditional_slope _ _)]
  have h := Finset.sum_le_sum hterm
  simp only [sum_const, card_range, nsmul_eq_mul] at h
  have hi : ((i-s:ℕ):ℝ) ≤ (i:ℝ)+1 := by
    exact_mod_cast (show i-s ≤ i+1 by omega)
  exact h.trans ((mul_le_mul_of_nonneg_right hi hA).trans_eq (mul_assoc _ _ _).symm)

/-- The full common error is exponentially small in the localization delay. -/
theorem localErrorBudget_integral : ∃ K : ℝ, 0 < K ∧ ∀ {i r : ℕ}, r ≤ i → 16 ≤ r →
    (∫ t in Ioc (1/2:ℝ) 1, localErrorBudget i r t) ≤ K*((i:ℝ)+1)*localScaleDecay r := by
  obtain ⟨B,hB,_,hpair⟩ := angular_short_energy_budget
  let D := 4*variationConstant/(1-densityRatio)
  have hD : 0 ≤ D := div_nonneg (mul_nonneg (by norm_num) variationConstant_pos.le)
    (sub_nonneg.mpr densityRatio_mem.2.le)
  let M := 60+8*Real.sqrt symbolEnergyConstant
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨6*B + 2*D + M/2, by positivity, ?_⟩
  intro i r hri hr
  let s := r/2
  let l := r/8
  let μ := volume.restrict (Ioc (1/2:ℝ) 1)
  let E (n : ℕ) (L t : ℝ) := L*(energy n t + energy (n+1) t)
  let c (n : ℕ) := (4:ℝ)^n/(4:ℝ)^r
  let v (t : ℝ) := ∑ j ∈ range (i-s), conditionalTailVariation (i-1-j-l) l (t/(1+t))
  have hv : Integrable v μ := integrable_finsetSum _ (fun _ _ => integrable_conditional_slope _ _)
  have hc (n : ℕ) : 0 ≤ c n := by dsimp [c]; positivity
  obtain ⟨h₁,h₂,h₃,_,_⟩ := local_floor_losses hr
  have hbase : 0 ≤ localScaleDecay r := by dsimp [localScaleDecay]; positivity
  have hcs : c s ≤ localScaleDecay r := by dsimp [c]; rw [four_pow_div_nat]; exact h₁
  have hcl : c l ≤ localScaleDecay r := by dsimp [c]; rw [four_pow_div_nat]; exact h₃
  have hrat : densityRatio^s ≤ localScaleDecay r := by
    rw [densityRatio, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤4)]; exact h₂
  have he (n a : ℕ) (hn : n ≤ i) (ha : c a ≤ localScaleDecay r) :
      (∫ t, E n (c a) t ∂μ) ≤ 3*B*(((i:ℝ)+1)*localScaleDecay r) := by
    have hp := (hpair n (c a) (hc a)).2
    have hnon (t : ℝ) : 0 ≤ c a*(energy n t+energy (n+1) t) :=
      mul_nonneg (hc _) (add_nonneg (zero_le_one.trans (energy_ge_one _ _)) (zero_le_one.trans (energy_ge_one _ _)))
    simp_rw [abs_of_nonneg (hnon _)] at hp
    apply hp.trans
    rw [mul_assoc, mul_le_mul_iff_right₀ (by positivity : 0 < 3*B)]
    exact mul_le_mul (by exact_mod_cast Nat.add_le_add_right hn 1) ha (hc a) (by positivity)
  have hs := he s s (by dsimp [s]; omega) hcs
  have hl := he i l (Nat.le_refl _) hcl
  have hw : (∫ t, |energyIncrement s t-limitingRate t| ∂μ) ≤ D*(((i:ℝ)+1)*localScaleDecay r) := by
    apply (angular_density_convergence.2.2 s).trans
    exact mul_le_mul_of_nonneg_left (hrat.trans (le_mul_of_one_le_left hbase
      (by linarith [Nat.cast_nonneg (α := ℝ) i]))) hD
  have hsum : (∫ t, v t ∂μ) ≤ M*(((i:ℝ)+1)*localScaleDecay r) := by
    apply (local_early_sum_slope_bound hri hr).trans_eq
    dsimp [M]; ring
  change (∫ t, (E s (c s) t+2*|energyIncrement s t-limitingRate t|) + (E i (c l) t+(1/2)*v t) ∂μ) ≤ _
  have hA : Integrable (E s (c s)) μ := energy_pair_integrable _ _
  have hB' : Integrable (E i (c l)) μ := energy_pair_integrable _ _
  have hw' : Integrable (fun t => |energyIncrement s t-limitingRate t|) μ := integrable_local_rate_error _
  have hleft : Integrable (fun t => E s (c s) t + 2*|energyIncrement s t-limitingRate t|) μ := hA.add (hw'.const_mul 2)
  have hright : Integrable (fun t => E i (c l) t + (1/2)*v t) μ := hB'.add (hv.const_mul (1/2))
  rw [integral_add hleft hright, integral_add hA (hw'.const_mul 2),
    integral_add hB' (hv.const_mul (1/2)), integral_const_mul (2:ℝ) (fun t => |energyIncrement s t-limitingRate t|),
    integral_const_mul (1/2:ℝ) v]
  linarith only [hs,hl,hw,hsum,
    show (6*B+2*D+M/2)*((i:ℝ)+1)*localScaleDecay r =
      2*(3*B*(((i:ℝ)+1)*localScaleDecay r))+2*(D*(((i:ℝ)+1)*localScaleDecay r))+
      (1/2)*(M*(((i:ℝ)+1)*localScaleDecay r)) by ring]

end Favard
