import Favard.OrderReduction

/-! From a stopping cover and a terminal energy budget to a uniform estimate.
There is one value of H for all intermediate depths up to a fixed N.
At exceptional slopes one can always use H = N. -/
noncomputable section
open Set MeasureTheory
namespace Favard

def hit (t : ℝ) (m : ℕ) := slopeLength m t / (1+t)

theorem hit_nonneg {t : ℝ} (ht : 0 ≤ t) (m : ℕ) : 0 ≤ hit t m :=
  div_nonneg (slopeLength_pos _ _).le (by linarith)

theorem hit_le_one {t : ℝ} (ht : 0 ≤ t) (m : ℕ) : hit t m ≤ 1 :=
  (div_le_one (by linarith)).mpr (slopeLength_le m ht)

theorem hit_antitone {t : ℝ} (ht : 0 ≤ t) : Antitone (hit t) :=
  fun _ _ h => div_le_div_of_nonneg_right (projLength_antitone 1 t h) (by linarith)

def stopBudget (N : ℕ) (t H : ℝ) : Prop :=
  1 ≤ H ∧ ∀ m : ℕ, 0 < m → 2*m ≤ N → ∀ V : ℝ, 1 ≤ V →
    ∃ q : ℝ, 0 ≤ q ∧ hit t (2*m) ≤ 7/V + hit t m * q ∧
      2*((m:ℝ)+1)*q ≤ 301*V*H

theorem stopBudget_exceptional {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    stopBudget N t N := by
  refine ⟨by exact_mod_cast hN, ?_⟩
  intro m hm hmN V hV
  have h₁ : (m:ℝ) + 1 ≤ N := by exact_mod_cast (show m+1 ≤ N by omega)
  refine ⟨1, zero_le_one, ?_, ?_⟩
  · rw [mul_one]
    exact (hit_antitone ht (show m ≤ 2*m by omega)).trans
      (le_add_of_nonneg_left (div_nonneg (by norm_num) (by linarith)))
  · nlinarith [mul_le_mul_of_nonneg_right hV (Nat.cast_nonneg (α := ℝ) N)]

theorem stopBudget_step {N : ℕ} {t H : ℝ} (ht : 0 ≤ t) (hb : stopBudget N t H)
    {m : ℕ} (hm : 0 < m) (hmN : 2*m ≤ N) :
    ((2*m:ℕ):ℝ) * hit t (2*m) ≤ (m:ℝ) * hit t m / 2 + 14336 * H := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hH : 0 < H := zero_lt_one.trans_le hb.1
  push_cast
  by_cases h : 1024 * H ≤ m
  · let V : ℝ := (m:ℝ)/(1024*H)
    have hV : 1 ≤ V := (le_div_iff₀ (by positivity)).mpr (by linarith)
    obtain ⟨q,hq,hs,hb'⟩ := hb.2 m hm hmN V hV
    have hvh : V * H = (m:ℝ)/1024 := by unfold V; field_simp
    have hquarter : q ≤ 1/4 := by
      rw [mul_assoc 301, hvh] at hb'
      apply (mul_le_mul_iff_right₀ hm').mp
      linarith
    have hcost : 2 * (m:ℝ) * (7 / V) = 14336 * H := by unfold V; field_simp; ring
    have hq' := mul_le_mul_of_nonneg_left hquarter (hit_nonneg ht m)
    linarith only [hcost, mul_le_mul_of_nonneg_left hs hm'.le,
      mul_le_mul_of_nonneg_left hq' hm'.le]
  · nlinarith [mul_le_mul_of_nonneg_left (hit_le_one ht (2*m)) hm'.le,
      mul_nonneg hm'.le (hit_nonneg ht m)]

theorem stopBudget_dyadic {N : ℕ} {t H : ℝ} (ht : 0 ≤ t) (hb : stopBudget N t H)
    (k : ℕ) (hk : 2^k ≤ N) :
    ((2^k:ℕ):ℝ) * hit t (2^k) ≤ 28672 * H := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_one, one_mul]
    linarith [hit_le_one ht 1, hb.1]
  | succ k ih =>
    rw [pow_succ'] at hk ⊢
    have h := stopBudget_step ht hb (by positivity : 0 < (2:ℕ)^k) hk
    linarith only [h, ih (by omega)]

theorem stopBudget_bound {N : ℕ} (hN : 0 < N) {t H : ℝ} (ht : 0 ≤ t)
    (ht' : t ≤ 1) (hb : stopBudget N t H) :
    (N:ℝ) * slopeLength N t ≤ 114688 * H := by
  let k := Nat.log 2 N
  have hk : 2^k ≤ N := Nat.pow_log_le_self _ hN.ne'
  have hlt : (N:ℝ) ≤ 2 * ((2^k:ℕ):ℝ) := by
    have hl : N < 2 * 2^k := by
      rw [← pow_succ']
      exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    exact_mod_cast hl.le
  have h₁ : slopeLength N t ≤ 2 * hit t (2^k) := by
    have he : (1+t) * hit t N = slopeLength N t :=
      mul_div_cancel₀ _ (show 1+t ≠ 0 by linarith)
    rw [← he]
    exact mul_le_mul (by linarith) (hit_antitone ht hk) (hit_nonneg ht N) (by norm_num)
  have h₂ := mul_le_mul hlt h₁ (slopeLength_pos N t).le (by positivity)
  linarith only [h₂, stopBudget_dyadic ht hb k hk]

/-- An integrable majorant may depend on the final depth and the interval.
The cover and energy bounds must use it simultaneously at all prefix depths. -/
def hasStopIntegral (n : ℕ) (a b R : ℝ) : Prop :=
  ∃ H : ℝ → ℝ, IntervalIntegrable H volume a b ∧
    (∀ t ∈ Ioo a b, stopBudget n t (H t)) ∧ (∫ t in a..b, H t) ≤ R

theorem bound_of_stopIntegral {n : ℕ} (hn : 0 < n) {a b R : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) (hs : hasStopIntegral n a b R) :
    (n:ℝ) * (∫ t in a..b, slopeLength n t) ≤ 114688 * R := by
  obtain ⟨H, hi, hstop, hR⟩ := hs
  rw [← intervalIntegral.integral_const_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hR (by norm_num : (0:ℝ) ≤ 114688))
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on_of_le_Ioo hab
    (((continuous_slopeLength n).intervalIntegrable a b).const_mul (n:ℝ))
    (hi.const_mul _) (fun t ht => stopBudget_bound hn (ha.trans ht.1.le)
      (ht.2.le.trans hb) (hstop t ht))

def nearStopping : Prop :=
  ∃ b A : ℝ, 0 < b ∧ 0 < A ∧ ∀ n : ℕ, 2 ≤ n → ∀ a : ℝ,
    0 < a → a ≤ 1/4 → a ≤ b →
    hasStopIntegral n (1/2+a) (1/2+2*a) (A * (1 + a * Real.log n))

def exteriorStopping : Prop :=
  ∀ c : ℝ, 1/2 < c → c < 1 → ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 2 ≤ n →
    hasStopIntegral n c 1 (B * Real.log n)

theorem nearShellBound_of_stopping (h : nearStopping) : nearShellBound := by
  obtain ⟨b, A, hb, hA, h⟩ := h
  refine ⟨b, 114688*A, hb, by positivity, ?_⟩
  intro n hn a ha ha' hab
  rw [mul_assoc]
  exact bound_of_stopIntegral (by omega) (by linarith) (by linarith) (by linarith)
    (h n hn a ha ha' hab)

theorem fixedExteriorBound_of_stopping (h : exteriorStopping) : fixedExteriorBound := by
  intro c hc hc'
  obtain ⟨B,hB,h⟩ := h c hc hc'
  refine ⟨114688*B, by positivity, ?_⟩
  intro n hn
  rw [mul_assoc]
  exact bound_of_stopIntegral (by omega) (by linarith) hc'.le le_rfl (h n hn)

theorem order_of_stopping (ha : nearStopping) (he : exteriorStopping) : OrderStatement :=
  order_of_near_and_fixed (nearShellBound_of_stopping ha) (fixedExteriorBound_of_stopping he)

end Favard
