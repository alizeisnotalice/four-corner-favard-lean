import Favard.LocalizedEnergy

/-! The logarithmic delay gives a fourth-power bound for the total error integral. -/

noncomputable section
open Set MeasureTheory Filter Finset
open scoped NNReal
namespace Favard

theorem strengthened_delay_cost {n : ℕ} (hn : 2 ≤ n) :
    (n:ℝ)^4*(n+1)*(delayDepth n + (n:ℝ)+1)*(4:ℝ)^(-(delayDepth n:ℝ)/160) ≤ delayErrorConstant := by
  let x : ℝ := 2+n
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hC := delayErrorConstant_pos
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ) by exact_mod_cast (by omega : 0 < n))
  have hdepth : delayDepth n + (n:ℝ)+1 ≤ delayErrorConstant*x := by
    have hk : 0 < (1920/Real.log 4+2/Real.log 2) := by positivity
    unfold delayErrorConstant; dsimp [x]
    linarith only [delayDepth_bound hn,mul_le_mul_of_nonneg_left hlog hk.le,hk]
  have hn₀ : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hnx : (n:ℝ) ≤ x := by dsimp [x]; linarith
  have hprod : (n:ℝ)^4*(n+1)*(delayDepth n + (n:ℝ)+1) ≤ x^4*x*(delayErrorConstant*x) :=
    mul_le_mul (mul_le_mul (pow_le_pow_left₀ hn₀ hnx 4)
        (by dsimp [x]; linarith : (n:ℝ)+1 ≤ x) (by positivity) (by positivity))
      hdepth (by positivity) (by positivity)
  have hbound := mul_le_mul hprod (delayDepth_decay n) (by positivity) (by positivity)
  refine hbound.trans ?_
  change x^4*x*(delayErrorConstant*x)*(1/x^6) ≤ delayErrorConstant
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  apply le_of_eq
  ring

/-- One common error budget at a fixed horizon; the good-slope assertion
only needs positive limiting rate where the budget is used. -/
theorem delay_error_squared_of_localized (h : localizedErrorLaw) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∃ E : ℝ → ℝ,
      IntegrableOn E (Ioc (1/2:ℝ) 1) ∧
      (n:ℝ)^4*(∫ t in Ioc (1/2:ℝ) 1, E t) ≤ C ∧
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
    have htotal := mul_le_mul_of_nonneg_left (strengthened_delay_cost hn) hC.le
    change C*((n:ℝ)^4*(n+1)*((r:ℝ)+n+1)*(4:ℝ)^(-(r:ℝ)/160)) ≤ _ at htotal
    linarith only [mul_le_mul_of_nonneg_left hs (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 4),htotal]
  · filter_upwards [ae_all_iff.mpr htest, ae_restrict_mem measurableSet_Ioc] with t ht hband
    refine ⟨sum_nonneg (fun j _ => (ht j).1),?_⟩
    intro hD he
    apply actual_stopBudget (r := r) (by linarith [hband.1]) hD (fun j _ => (ht j).1) he
    intro j _ g hg hLip
    exact (ht j).2 g hg (by simpa using hLip)

/-- The unconditional localization error used in the support square moment. -/
theorem delay_error_squared :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∃ E : ℝ → ℝ,
      IntegrableOn E (Ioc (1/2:ℝ) 1) ∧
      (n:ℝ)^4*(∫ t in Ioc (1/2:ℝ) 1, E t) ≤ C ∧
      ∀ᵐ t ∂volume.restrict (Ioc (1/2:ℝ) 1), 0 ≤ E t ∧
        (0 < limitingRate t → E t ≤ 1 →
          stopBudget n t (1+energy (delayDepth n+1) t / limitingRate t)) :=
  delay_error_squared_of_localized localized_energy_law

end Favard
