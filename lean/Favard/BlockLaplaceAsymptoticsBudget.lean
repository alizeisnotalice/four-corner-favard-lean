import Favard.BlockLaplaceAsymptotics

/-! Explicit scalar bounds for the normalized sum of the delayed errors. -/
noncomputable section
open Filter Topology
namespace Favard

/-- The scalar obtained after adding the per-block shell budgets. `C` bounds
all ordinary moment and localized error coefficients, `R` is the normalized
rate defect, and `V` is the normalized signed variance defect. -/
def blockLaplaceExplicitScalarBudget (n : ℕ) (A a C R V : ℝ) : ℝ :=
  let x : ℝ := n
  let L : ℝ := logarithmicBlockLength n
  let d : ℝ := delayDepth n
  let θ := blockLaplaceDelayTheta n
  let ρ := blockLaplaceDelayRho n
  let Q := 2*A/(x*a)
  let q := (x^4)⁻¹
  let δ := (x^6)⁻¹
  let η := (x^2)⁻¹
  let κ := x^4
  let P := 4*L*a
  let D := C*d/L*(x*a^2)
  let W := C*x*a^2
  let E := C*x*a^2
  3144*A^2*L/x + x*(Q^2*θ*D/2 + (Q^2*θ⁻¹/2+Q*κ⁻¹/2)*W +
    (2*x)*(Q+2*Q*κ)*δ*a + Q^2*D + Q^2/2*(2*C*x*(x+1)*δ + 4*x*R*a^2 +
    (2*x)*a*(2*P+4*x^4+4*P*x^2)*δ + 4*x*a*(η+Q*ρ/2+q)*E +
    (2*θ+P*Q*ρ⁻¹/2)*D + (2*θ⁻¹)*W + V*x*a^2))

def blockLaplaceScalarConstant (A C : ℝ) : ℝ :=
  let b := 2*A
  3144*A^2 + 10*b^2*C + 2*b^3*C + b*C/2 + 6*b + 28*b^2

set_option maxHeartbeats 1600000 in
/-- A single decaying scalar controls all terms except the two signed
asymptotic error coefficients. -/
theorem blockLaplaceExplicitScalarBudget_le {n : ℕ} {A a C R V : ℝ}
    (hn : 1 ≤ n) (hL : 0 < logarithmicBlockLength n) (hLn : logarithmicBlockLength n ≤ n)
    (hθ : 1 ≤ blockLaplaceDelayTheta n) (hA : 0 < A) (hC : 0 ≤ C)
    (ha : 0 < a) (ha' : a ≤ 1) (hna : 1 ≤ (n:ℝ)*a) :
    blockLaplaceExplicitScalarBudget n A a C R V ≤
      blockLaplaceScalarConstant A C * blockLaplaceScalarDecay n + (2*A)^2*(2*R+V/2) := by
  let x : ℝ := n
  let L : ℝ := logarithmicBlockLength n
  let d : ℝ := delayDepth n
  let θ := blockLaplaceDelayTheta n
  let ρ := blockLaplaceDelayRho n
  let b := 2*A
  let Q := b/(x*a)
  let q := (x^4)⁻¹
  let δ := (x^6)⁻¹
  let η := (x^2)⁻¹
  let κ := x^4
  let P := 4*L*a
  let I := x⁻¹
  let X := L/x
  let Y := θ*d/L
  let Z := θ⁻¹
  let H := d/(x*ρ)
  let S := blockLaplaceScalarDecay n
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast hn
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hL₀ : 0 < L := by dsimp [L]; exact_mod_cast hL
  have hLx : L ≤ x := by dsimp [L,x]; exact_mod_cast hLn
  have hd₀ : 0 ≤ d := Nat.cast_nonneg _
  have hθ₀ : 0 < θ := zero_lt_one.trans_le hθ
  have hρ₀ : 0 < ρ := Real.rpow_pos_of_pos hx₀ _
  have hb : 0 < b := by dsimp [b]; positivity
  have hP₀ : 0 ≤ P := by dsimp [P]; positivity
  have hP : P ≤ 4*x := by
    dsimp [P]
    calc
      _ ≤ 4*x*1 := by gcongr
      _ = _ := mul_one _
  have hx3 : x ≤ x^3 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hx (show (1:ℕ) ≤ 3 by norm_num))
  have hx4 : x ≤ x^4 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hx (show (1:ℕ) ≤ 4 by norm_num))
  have hx34 : x^3 ≤ x^4 := pow_le_pow_right₀ hx (by norm_num)
  have hI3 : (x^3)⁻¹ ≤ I := inv_anti₀ hx₀ hx3
  have hY : (3/2*θ+1)*d/L ≤ (5/2)*Y := by
    calc
      _ ≤ (5/2*θ)*d/L := by gcongr; linarith
      _ = _ := by dsimp [Y]; ring
  have hκ : x*a*κ⁻¹ ≤ I := by
    calc
      _ ≤ x*1*κ⁻¹ := by gcongr
      _ = (x^3)⁻¹ := by dsimp [κ]; field_simp
      _ ≤ _ := hI3
  have hlin : (2*x)*(1+2*κ)*δ ≤ 6*I := by
    have hk : 1 ≤ κ := one_le_pow₀ hx
    calc
      _ ≤ (2*x)*(3*κ)*δ := by gcongr; linarith
      _ = _ := by dsimp [I,κ,δ]; field_simp; ring
  have hlocal : (x+1)*δ/a^2 ≤ 2*I := by
    have hia : a⁻¹ ≤ x := (inv_le_iff_one_le_mul₀ ha).mpr (by simpa [mul_comm] using hna)
    calc
      _ = (x+1)*δ*(a⁻¹)^2 := by ring
      _ ≤ (2*x)*δ*x^2 := by gcongr; linarith
      _ = 2*(x^3)⁻¹ := by dsimp [δ]; field_simp
      _ ≤ _ := by gcongr
  have hgeom : (2*x)/(x*a)*(2*P+4*x^4+4*P*x^2)*δ ≤ 56*I := by
    have hterm : 4*P*x^2 ≤ 16*x^4 := by
      calc
        _ ≤ 4*(4*x)*x^2 := by gcongr
        _ = 16*x^3 := by ring
        _ ≤ _ := by gcongr
    have hp' := hP.trans (mul_le_mul_of_nonneg_left hx4 (by norm_num : (0:ℝ) ≤ 4))
    have hsum : 2*P+4*x^4+4*P*x^2 ≤ 28*x^4 := by linarith only [hp',hterm]
    calc
      _ ≤ (2*x)*(28*x^4)*δ := by
        gcongr
        exact div_le_self (by positivity) hna
      _ = _ := by dsimp [I,δ]; field_simp; ring
  have hE : x*a*(η+Q*ρ/2+q) ≤ 2*I+b*ρ/2 := by
    have hη : x*a*η ≤ I := by
      calc
        _ ≤ x*1*η := by gcongr
        _ = _ := by dsimp [η,I]; field_simp
    have hq : x*a*q ≤ I := hκ
    have hQ : x*a*(Q*ρ/2) = b*ρ/2 := by dsimp [Q]; field_simp
    rw [mul_add, mul_add, hQ]
    linarith only [hη,hq]
  have hnorm : blockLaplaceExplicitScalarBudget n A a C R V =
      3144*A^2*X + b^2*C*((3/2*θ+1)*d/L+3/2*Z) + b*C/2*(x*a*κ⁻¹) +
      b*((2*x)*(1+2*κ)*δ) + b^2*C*((x+1)*δ/a^2) +
      b^2/2*((2*x)/(x*a)*(2*P+4*x^4+4*P*x^2)*δ) +
      2*b^2*C*(x*a*(η+Q*ρ/2+q)) + b^3*C*H + b^2*(2*R+V/2) := by
    dsimp [blockLaplaceExplicitScalarBudget, X,Y,Z,H,Q,q,δ,η,κ,P,b,x,L,d,θ,ρ]
    field_simp [hx₀.ne', ha.ne', hL₀.ne', hθ₀.ne', hρ₀.ne']
    ring
  have hsum : blockLaplaceExplicitScalarBudget n A a C R V ≤
      3144*A^2*X + (5/2*b^2*C)*Y + (3/2*b^2*C)*Z + b^3*C*H +
      b^3*C*ρ + (b*C/2+6*b+6*b^2*C+28*b^2)*I + b^2*(2*R+V/2) := by
    rw [hnorm]
    calc
      _ ≤ 3144*A^2*X + b^2*C*((5/2)*Y+3/2*Z) + b*C/2*I + b*(6*I) +
          b^2*C*(2*I) + b^2/2*(56*I) + 2*b^2*C*(2*I+b*ρ/2) + b^3*C*H +
          b^2*(2*R+V/2) := by gcongr
      _ = _ := by ring
  refine hsum.trans ?_
  have hX₀ : 0 ≤ X := by dsimp [X]; positivity
  have hY₀ : 0 ≤ Y := by dsimp [Y]; positivity
  have hZ₀ : 0 ≤ Z := by dsimp [Z]; positivity
  have hH₀ : 0 ≤ H := by dsimp [H]; positivity
  have hI₀ : 0 ≤ I := by dsimp [I]; positivity
  have hS : S = X+Y+Z+H+ρ+I := rfl
  have hxS : X ≤ S := by rw [hS]; linarith only [hY₀,hZ₀,hH₀,hρ₀,hI₀]
  have hyS : Y ≤ S := by rw [hS]; linarith only [hX₀,hZ₀,hH₀,hρ₀,hI₀]
  have hzS : Z ≤ S := by rw [hS]; linarith only [hX₀,hY₀,hH₀,hρ₀,hI₀]
  have hhS : H ≤ S := by rw [hS]; linarith only [hX₀,hY₀,hZ₀,hρ₀,hI₀]
  have hρS : ρ ≤ S := by rw [hS]; linarith only [hX₀,hY₀,hZ₀,hH₀,hI₀]
  have hiS : I ≤ S := by rw [hS]; linarith only [hX₀,hY₀,hZ₀,hH₀,hρ₀]
  calc
    _ ≤ 3144*A^2*S + (5/2*b^2*C)*S + (3/2*b^2*C)*S + b^3*C*S +
        b^3*C*S + (b*C/2+6*b+6*b^2*C+28*b^2)*S + b^2*(2*R+V/2) := by gcongr
    _ = _ := by dsimp [blockLaplaceScalarConstant, b, S]; ring

/-- The explicit scalar majorant fits any prescribed remainder on the entire
polynomial window, with both independently controlled signed errors sampled
at one common accuracy. -/
theorem blockLaplaceExplicitScalarBudget_eventually {A γ C ε : ℝ}
    (hA : 0 < A) (hγ : 0 < γ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ n : ℕ in atTop, ∀ a : ℝ,
      (n:ℝ)^(-1+γ) ≤ a → a ≤ (n:ℝ)^(-γ) →
      ∀ R V : ℝ, R ≤ σ → V ≤ σ → blockLaplaceExplicitScalarBudget n A a C R V ≤ ε := by
  let σ := ε/(5*(2*A)^2)
  have hσ : 0 < σ := by dsimp [σ]; positivity
  refine ⟨σ,hσ,?_⟩
  have hlim := blockLaplaceScalarDecay_tendsto.const_mul (blockLaplaceScalarConstant A C)
  rw [mul_zero] at hlim
  filter_upwards [blockLaplace_logarithmic_parameter_eventually, blockLaplace_polynomialShell_numeric hγ,
    logarithmicBlockLength_eventually_pos, hlim.eventually_lt_const (show 0 < ε/2 by positivity)]
    with n hn hnum hL ht
  intro a hal hau R V hR hV
  obtain ⟨hn₂,hθ,_,hLn⟩ := hn
  obtain ⟨ha,ha',hna⟩ := hnum a hal hau
  have h := blockLaplaceExplicitScalarBudget_le (by omega : 1 ≤ n) hL hLn hθ hA hC ha
    (ha'.trans (by norm_num)) hna (R:=R) (V:=V)
  refine h.trans ?_
  have hRV : (2*A)^2*(2*R+V/2) ≤ ε/2 := by
    calc
      _ ≤ (2*A)^2*(2*σ+σ/2) := by gcongr
      _ = _ := by dsimp [σ]; field_simp; ring
  linarith only [ht,hRV]

/-- A signed defect proportional to the angular width is uniformly small on
these windows. The rate error may be fixed at the chosen tolerance. -/
theorem blockLaplaceExplicitScalarBudget_eventually_linear_defect {A γ C Cv ε : ℝ}
    (hA : 0 < A) (hγ : 0 < γ) (hC : 0 ≤ C) (hCv : 0 ≤ Cv) (hε : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ n : ℕ in atTop, ∀ a : ℝ,
      (n:ℝ)^(-1+γ) ≤ a → a ≤ (n:ℝ)^(-γ) →
      blockLaplaceExplicitScalarBudget n A a C σ (Cv*a) ≤ ε := by
  obtain ⟨σ,hσ,h⟩ := blockLaplaceExplicitScalarBudget_eventually hA hγ hC hε
  have hlim := ((tendsto_rpow_neg_atTop hγ).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul Cv
  rw [mul_zero] at hlim
  refine ⟨σ,hσ,?_⟩
  filter_upwards [h,hlim.eventually_lt_const hσ] with n hn hsmall
  intro a halo hahi
  exact hn a halo hahi σ (Cv*a) le_rfl ((mul_le_mul_of_nonneg_left hahi hCv).trans hsmall.le)

end Favard
