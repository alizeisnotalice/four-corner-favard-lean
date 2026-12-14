import Favard.BlockLaplaceMeshFinite
import Favard.BlockLaplaceAsymptoticsBudget

/-! Comparison of the geometric mesh budget with the scalar limit budget. -/
noncomputable section
namespace Favard

set_option maxHeartbeats 850000 in
theorem logarithmicLaplaceMesh_budget_le_explicit (n : ℕ) {A a C R Cv : ℝ}
    (hn : 0 < n) (hA : 0 < A) (ha : 0 < a) (hLn : 0 < logarithmicBlockLength n) :
    let x := (n:ℝ)
    let L := (logarithmicBlockLength n:ℝ)
    let d := (delayDepth n:ℝ)
    let Q := 2*A/(x*a)
    let δ := (x^6)⁻¹
    let M := blockLaplaceCommonStepBudget (logarithmicBlockLength n) a Q ((x^4)⁻¹) δ
      (blockLaplaceDelayTheta n) ((x^2)⁻¹) (blockLaplaceDelayRho n) (x^4)
      (C*d*a^2) (C*L*a^2) (C*x*a^2) (C*L*(x+1)*δ) (R*a^2) (Cv*L*a^3)
    x*(Q^2/2*(1572*L*a^2)+(x/L)*M) ≤ blockLaplaceExplicitScalarBudget n A a C R (Cv*a) := by
  intro x L d Q δ M
  let θ := blockLaplaceDelayTheta n
  let ρ := blockLaplaceDelayRho n
  let q := (x^4)⁻¹
  let η := (x^2)⁻¹
  let κ := x^4
  let P := 4*L*a
  let k := x/L
  let D := C*d/L*(x*a^2)
  let W := C*x*a^2
  let G₁ := (Q+2*Q*κ)*δ*a
  let G₂ := a*(2*P+4*x^4+4*P*x^2)*δ
  let U := Q^2*θ*D/2+(Q^2*θ⁻¹/2+Q*κ⁻¹/2)*W+Q^2*D+Q^2/2*
    (2*(C*x*(x+1)*δ)+4*x*R*a^2+4*x*a*(η+Q*ρ/2+q)*W+
      (2*θ+P*Q*ρ⁻¹/2)*D+(2*θ⁻¹)*W+(Cv*a)*x*a^2)
  have hx : 0 < x := by dsimp [x]; exact_mod_cast hn
  have hL₁ : 1 ≤ L := by dsimp [L]; exact_mod_cast (Nat.succ_le_of_lt hLn)
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hG₁ : 0 ≤ G₁ := by dsimp [G₁,κ,δ]; positivity
  have hG₂ : 0 ≤ G₂ := by dsimp [G₂,P,δ]; positivity
  have hk : k ≤ 2*x := by
    change x/L ≤ 2*x
    apply (div_le_iff₀ hL).mpr
    nlinarith only [mul_nonneg hx.le (sub_nonneg.mpr hL₁),hx.le]
  have hkL : k*L=x := div_mul_cancel₀ _ hL.ne'
  have hfirst : x*(Q^2/2*(1572*L*a^2)) = 3144*A^2*L/x := by
    dsimp only [Q]
    field_simp <;> ring
  have hD : k*(C*d*a^2)=D := by dsimp only [k,D]; ring
  have hW : k*(C*L*a^2)=W := by
    rw [show k*(C*L*a^2) = C*(k*L)*a^2 by ring,hkL]
  have hS : k*(C*L*(x+1)*δ)=C*x*(x+1)*δ := by
    rw [show k*(C*L*(x+1)*δ) = C*(k*L)*(x+1)*δ by ring,hkL]
  have hR : k*(4*L*(R*a^2))=4*x*R*a^2 := by
    rw [show k*(4*L*(R*a^2)) = 4*(k*L)*R*a^2 by ring,hkL]
  have hE : k*P=4*x*a := by
    rw [show k*P=4*(k*L)*a by dsimp only [P]; ring,hkL]
  have hV : k*(Cv*L*a^3)=(Cv*a)*x*a^2 := by
    rw [show k*(Cv*L*a^3)=Cv*(k*L)*a^3 by ring,hkL]; ring
  have hmain : k*M=U+k*G₁+Q^2/2*(k*G₂) := by
    dsimp only [M,U,G₁,G₂,blockLaplaceCommonStepBudget]
    rw [← hD,← hW,← hS,← hR,← hE,← hV]
    have hWraw : k*(C*L*a^2)=C*x*a^2 := hW
    rw [← hWraw]
    simp only [q,η,inv_inv]
    dsimp only [P,θ,ρ,κ,L]
    ring
  calc
    _ = 3144*A^2*L/x+x*(U+k*G₁+Q^2/2*(k*G₂)) := by rw [mul_add,hfirst,hmain]
    _ ≤ 3144*A^2*L/x+x*(U+(2*x)*G₁+Q^2/2*((2*x)*G₂)) := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ hx.le
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hk hG₁))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hG₂) (by positivity))
    _ = _ := by dsimp only [blockLaplaceExplicitScalarBudget,U,G₁,G₂,D,W,P,θ,ρ,q,η,κ]; ring

end Favard
