import Favard.Basic

/-! Scalar exponents in the long-pattern contribution to the third moment. -/
noncomputable section
namespace Favard

/-- The two errors from freezing and from Fourier smoothing have a common
decay on the three-quarter prefix scale. -/
theorem signed_triple_scale_decay {s m b : ℝ} (hs : 0 ≤ s) (hmb : m+b=s)
    (hml : 3*s/4-1 ≤ m) (hmu : m ≤ 3*s/4) :
    (4:ℝ)^(2*(1/4096:ℝ)*m) * ((4:ℝ)^(-m)*((4:ℝ)^b)^2 + (4:ℝ)^(-b/64)) ≤
      65*(4:ℝ)^(-s/512) := by
  have h₄ : 0 < (4:ℝ) := by norm_num
  have hmul (x y : ℝ) : (4:ℝ)^x * (4:ℝ)^y = (4:ℝ)^(x+y) :=
    (Real.rpow_add h₄ x y).symm
  have hsq : ((4:ℝ)^b)^2 = (4:ℝ)^(b+b) := by rw [pow_two,hmul]
  have hmesh : 2*(1/4096:ℝ)*m+(-m+(b+b)) ≤ -s/512+3 := by linarith
  have htail : 2*(1/4096:ℝ)*m+(-b/64) ≤ -s/512 := by linarith
  simp only [mul_add,hsq,hmul]
  have H₁ := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) hmesh
  have H₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) htail
  rw [Real.rpow_add h₄ (-s/512) 3, show (4:ℝ)^(3:ℝ) = 64 by norm_num] at H₁
  linarith only [H₁,H₂]

/-- At terminal depth at least (8192log_4 n), summing at most
(12(n+1)^2) long patterns costs (O(n^{-12})). -/
theorem signed_triple_long_pattern_total {n a s : ℝ} (hn : 1 ≤ n) (ha : n⁻¹ ≤ a)
    (hs : 8192*Real.log n/Real.log 4 ≤ s) :
    12*(n+1)^2*a⁻¹^2*(4:ℝ)^(-s/512) ≤ 48*n^(-12:ℝ) := by
  have hn₀ : 0<n := zero_lt_one.trans_le hn
  have ha₀ : 0<a := (inv_pos.mpr hn₀).trans_le ha
  have hl : 0<Real.log 4 := Real.log_pos (by norm_num)
  have hlog := (div_le_iff₀ hl).mp hs
  have hex : Real.log 4*(-s/512) ≤ Real.log n*(-16:ℝ) := by linarith only [hlog]
  have hω : (4:ℝ)^(-s/512) ≤ n^(-16:ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 4), Real.rpow_def_of_pos hn₀]
    exact Real.exp_le_exp.mpr hex
  have hrec := inv_le_inv₀ ha₀ (inv_pos.mpr hn₀) |>.2 ha
  rw [inv_inv] at hrec
  have hn2 : (n+1)^2 ≤ (2*n)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have ha2 : a⁻¹^2 ≤ n^2 := pow_le_pow_left₀ (by positivity) hrec 2
  calc
    _ ≤ 12*(2*n)^2*n^2*n^(-16:ℝ) := by gcongr
    _ = 48*n^(-12:ℝ) := by
      calc
        _ = 48*(n^4*n^(-16:ℝ)) := by ring
        _ = _ := by
          rw [← Real.rpow_natCast n 4,← Real.rpow_add hn₀]
          norm_num

end Favard
