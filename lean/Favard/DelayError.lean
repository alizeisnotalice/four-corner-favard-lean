import Favard.ActualStopping
import Favard.AngularDensity
import Favard.ExteriorRatio

/-! The common localized energy estimate, with its simultaneous test quantifier,
and the integral cost of choosing the manuscript's logarithmic delay. -/
noncomputable section
open Set MeasureTheory Filter Finset
open scoped NNReal
namespace Favard

def localizedErrorLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ i r : ℕ, 16 ≤ r → r ≤ i → ∃ e : ℝ → ℝ,
    IntegrableOn e (Ioc (1/2:ℝ) 1) ∧
    (∫ t in Ioc (1/2:ℝ) 1, e t) ≤ C*((i:ℝ)+1)*(4:ℝ)^(-(r:ℝ)/160) ∧
    ∀ᵐ t ∂volume.restrict (Ioc (1/2:ℝ) 1), 0 ≤ e t ∧
      ∀ g : ℝ → ℝ, (∀ x, |g x| ≤ 1) → LipschitzWith ((4:ℝ≥0)^(i-r)) g →
        |delayEnergy (i+1) t g-delayEnergy i t g-
          2*limitingRate t*(∫ x, g x ∂projectionLaw t)| ≤ e t

theorem delayDepth_large {n : ℕ} (hn : 2 ≤ n) : 16 ≤ delayDepth n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₄ : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h := Real.log_le_log (by norm_num : (0:ℝ)<4) (show 4 ≤ 2+(n:ℝ) by linarith)
  have hle : (16:ℝ) ≤ 960*Real.log (2+n)/Real.log 4 := (le_div_iff₀ h₄).mpr (by linarith)
  have hadd : (16:ℝ) ≤ (delayDepth n : ℝ) := hle.trans (Nat.le_ceil _)
  exact_mod_cast hadd

theorem delayDepth_decay (n : ℕ) :
    (4:ℝ)^(-(delayDepth n:ℝ)/160) ≤ 1/(2+(n:ℝ))^6 := by
  have h₄ : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h := (div_le_iff₀ h₄).mp (Nat.le_ceil (960*Real.log (2+(n:ℝ))/Real.log 4))
  have he := (Real.exp_le_exp).mpr (show Real.log 4*(-(delayDepth n:ℝ)/160) ≤
    Real.log (2+(n:ℝ))*(-(6:ℝ)) by unfold delayDepth; linarith only [h])
  rw [← Real.rpow_def_of_pos (by norm_num : (0:ℝ)<4), ← Real.rpow_def_of_pos (by positivity),
    Real.rpow_neg (by positivity : (0:ℝ) ≤ 2+n)] at he
  simpa only [Real.rpow_ofNat, one_div] using he

def delayErrorConstant : ℝ := (1920/Real.log 4+2/Real.log 2)+1

theorem delayErrorConstant_pos : 0 < delayErrorConstant := by unfold delayErrorConstant; positivity

theorem total_delay_cost {n : ℕ} (hn : 2 ≤ n) :
    (n:ℝ)*(n+1)*(delayDepth n + (n:ℝ)+1)*(4:ℝ)^(-(delayDepth n:ℝ)/160) ≤ delayErrorConstant := by
  let x : ℝ := 2+n
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hC := delayErrorConstant_pos
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ) by exact_mod_cast (by omega : 0 < n))
  have hdepth : delayDepth n + (n:ℝ)+1 ≤ delayErrorConstant*x := by
    have hk : 0 < (1920/Real.log 4+2/Real.log 2) := by positivity
    unfold delayErrorConstant; dsimp [x]
    linarith only [delayDepth_bound hn,mul_le_mul_of_nonneg_left hlog hk.le,hk]
  have hprod : (n:ℝ)*(n+1)*(delayDepth n + (n:ℝ)+1) ≤ x*x*(delayErrorConstant*x) :=
    mul_le_mul (mul_le_mul (by dsimp [x]; linarith : (n:ℝ) ≤ x)
        (by dsimp [x]; linarith : (n:ℝ)+1 ≤ x) (by positivity) hx'.le)
      hdepth (by positivity) (mul_self_nonneg x)
  have hbound := mul_le_mul hprod (delayDepth_decay n) (by positivity) (by positivity)
  change _ ≤ delayErrorConstant
  apply hbound.trans
  change x*x*(delayErrorConstant*x)*(1/x^6) ≤ _
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  have hpow : x^3 ≤ x^6 := pow_le_pow_right₀ hx (by decide)
  linarith only [mul_le_mul_of_nonneg_left hpow hC.le]

/-- One common error budget at a fixed horizon; the good-slope assertion
only needs positive limiting rate where the budget is used. -/
theorem delay_error_of_localized (h : localizedErrorLaw) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∃ E : ℝ → ℝ,
      IntegrableOn E (Ioc (1/2:ℝ) 1) ∧
      (n:ℝ)*(∫ t in Ioc (1/2:ℝ) 1, E t) ≤ C ∧
      ∀ᵐ t ∂volume.restrict (Ioc (1/2:ℝ) 1), 0 ≤ E t ∧
        (0 < limitingRate t → E t ≤ 1 →
          stopBudget n t (1+energy (delayDepth n+1) t / limitingRate t)) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C*delayErrorConstant, mul_pos hC delayErrorConstant_pos,?_⟩
  intro n hn
  let r := delayDepth n
  have hdata (j : ℕ) := h (r+j) r (delayDepth_large hn) (by omega)
  choose e hi hI htest using hdata
  let E := fun t => ∑ j ∈ range (n+1), e j t
  refine ⟨E,integrable_finsetSum _ (fun j _ => hi j),?_,?_⟩
  · have hterm (j : ℕ) (hj : j ∈ range (n+1)) :
        (∫ t in Ioc (1/2:ℝ) 1, e j t) ≤ C*((r:ℝ)+n+1)*(4:ℝ)^(-(r:ℝ)/160) := by
      have hjn : (j:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
      refine (hI j).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) hC.le
    dsimp [E]
    rw [integral_finsetSum _ (fun j _ => hi j)]
    have hs := sum_le_sum hterm
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hs
    have htotal := mul_le_mul_of_nonneg_left (total_delay_cost hn) hC.le
    change C*((n:ℝ)*(n+1)*((r:ℝ)+n+1)*(4:ℝ)^(-(r:ℝ)/160)) ≤ _ at htotal
    linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) n),htotal]
  · filter_upwards [ae_all_iff.mpr htest, ae_restrict_mem measurableSet_Ioc] with t ht hband
    refine ⟨sum_nonneg (fun j _ => (ht j).1),?_⟩
    intro hD he
    apply actual_stopBudget (r := r) (by linarith [hband.1]) hD (fun j _ => (ht j).1) he
    intro j _ g hg hLip
    exact (ht j).2 g hg (by simpa using hLip)

end Favard
