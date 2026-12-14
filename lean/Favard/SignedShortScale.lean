import Favard.SignedTripleMultiplicity
import Favard.TriplePatternsIntegral

/-! Polynomial angular windows admit a uniform pointwise multiplicity bound
through the logarithmic depth used in the signed third moment. -/

noncomputable section
open Set
namespace Favard

/-- The short depth in the signed triple estimate. -/
def signedShortDepth (n : ℕ) : ℕ := ⌈8192*(Real.log (n:ℝ)/Real.log 4)⌉₊

theorem signedShortScale (γ : ℝ) (hγ : 0 < γ) :
    ∃ M ≥ (1:ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ l : ℕ, l ≤ signedShortDepth n →
      ∀ a : ℝ, a ≤ (n:ℝ)^(-γ) → ∀ t ∈ Icc (1/2:ℝ) 1,
        tilt t ≤ 3*a → ∀ x, Z l t x ≤ M := by
  let A := max (Real.log 4) (max (4*Real.log 4/γ) (2*(Real.log 6+1)/γ))
  let N := ⌈Real.exp A⌉₊
  let B := (32772:ℝ)/γ
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨(2:ℝ)^(B+1), Real.one_le_rpow (by norm_num) (by linarith), N, ?_⟩
  intro n hn l hl a ha t ht hp x
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hne : Real.exp A ≤ (n:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have hn₀ : 0 < (n:ℝ) := (Real.exp_pos _).trans_le hne
  have hna : A ≤ Real.log (n:ℝ) := (Real.le_log_iff_exp_le hn₀).mpr hne
  have h₁ : Real.log 4 ≤ Real.log (n:ℝ) := (le_max_left _ _).trans hna
  have h₂ : 4*Real.log 4/γ ≤ Real.log (n:ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hna)
  have h₃ : 2*(Real.log 6+1)/γ ≤ Real.log (n:ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hna)
  have hsmall : Real.log 6 < γ*Real.log (n:ℝ)/2 := by
    have h := (div_le_iff₀ hγ).mp h₃
    linarith only [h]
  let Y := Real.log (n:ℝ)/Real.log 4
  have hY : 1 ≤ Y := (le_div_iff₀ hlog4).mpr (by simpa using h₁)
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hYeq : Y*Real.log 4 = Real.log (n:ℝ) := div_mul_cancel₀ _ hlog4.ne'
  have hlarge : (2:ℝ) ≤ γ*Y/2 := by
    apply (mul_le_mul_iff_of_pos_right hlog4).mp
    calc
      _ ≤ γ*Real.log (n:ℝ)/2 := by linarith only [(div_le_iff₀ hγ).mp h₂]
      _ = _ := by rw [← hYeq]; ring
  let L := ⌊γ*Y/2⌋₊
  have hLu : (L:ℝ) ≤ γ*Y/2 := Nat.floor_le (by positivity)
  have hLl : γ*Y/4 ≤ (L:ℝ) := by
    have h := Nat.lt_floor_add_one (γ*Y/2)
    change γ*Y/2 < (L:ℝ)+1 at h
    linarith only [h,hlarge]
  have hL : 0 < (L:ℝ) := lt_of_lt_of_le (by positivity : 0 < γ*Y/4) hLl
  have hLnat : 0 < L := by exact_mod_cast hL
  have hstep : (4:ℝ)^L ≤ Real.exp (γ*Real.log (n:ℝ)/2) := by
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 4), ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right hLu hlog4.le).trans_eq (by rw [← hYeq]; ring)
  have htilt : 2*tilt t*(4:ℝ)^L < 1 := by
    calc
      _ ≤ (6*(n:ℝ)^(-γ))*(4:ℝ)^L :=
        mul_le_mul_of_nonneg_right (by linarith only [hp,ha]) (by positivity)
      _ ≤ (6*(n:ℝ)^(-γ))*Real.exp (γ*Real.log (n:ℝ)/2) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = Real.exp (Real.log 6-γ*Real.log (n:ℝ)/2) := by
        rw [Real.rpow_def_of_pos hn₀]
        nth_rw 1 [← Real.exp_log (by norm_num : (0:ℝ) < 6)]
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ < 1 := Real.exp_lt_one_iff.mpr (sub_neg.mpr hsmall)
  have hceil : ((signedShortDepth n : ℕ):ℝ) < 8192*Y+1 := Nat.ceil_lt_add_one (by positivity)
  have hlcast : (l:ℝ) ≤ (signedShortDepth n:ℝ) := Nat.cast_le.mpr hl
  have hl' : (l:ℝ) ≤ 8193*Y := by linarith only [hlcast,hceil,hY]
  have hcomp : 8193*Y ≤ B*(L:ℝ) := by
    calc
      _ = B*(γ*Y/4) := by dsimp [B]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLl hB
  have hquot : (((l/L:ℕ):ℝ)) ≤ B := by
    apply (mul_le_mul_iff_of_pos_right hL).mp
    have h := Nat.div_mul_le_self l L
    exact (show (((l/L:ℕ):ℝ))*(L:ℝ) ≤ (l:ℝ) by exact_mod_cast h).trans (hl'.trans hcomp)
  refine (Z_smallAngle_blocks l L hLnat ht.1 ht.2 htilt x).trans ?_
  rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hquot])

/-- The signed cubic theorem's short multiplicity hypothesis on the support
of an angular weight. -/
theorem signedShortScale_angular (γ : ℝ) (hγ : 0 < γ) :
    ∃ M ≥ (1:ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ l : ℕ, l ≤ signedShortDepth n →
      ∀ a : ℝ, a ≤ (n:ℝ)^(-γ) → ∀ W : ℝ → ℝ,
        (∀ z ∈ Icc (1/3:ℝ) (1/2), W z ≠ 0 → tilt (TriplePatterns.bandSlope z) ≤ 3*a) →
        ∀ z ∈ Icc (1/3:ℝ) (1/2), W z ≠ 0 → ∀ x, Z l (TriplePatterns.bandSlope z) x ≤ M := by
  obtain ⟨M,hM,N,h⟩ := signedShortScale γ hγ
  refine ⟨M,hM,N,?_⟩
  intro n hn l hl a ha W hW z hz hWz x
  have hs := TriplePatterns.slope_facts hz
  exact h n hn l hl a ha _ ⟨hs.1,hs.2.1⟩ (hW z hz hWz) x

end Favard
