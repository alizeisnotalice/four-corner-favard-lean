import Favard.BlockLaplaceFirst
import Favard.BlockLaplaceWindow

/-! Uniform ordinary block budgets on the logarithmic mesh. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

/-- All bounds refer to unnormalized angular integrals. The signed defect
is retained until after angular integration. -/
def blockLaplaceCommonStepBudget (L : ℕ) (a Q q δ θ η ρ κ D W E S R V : ℝ) : ℝ :=
  let P := 4*(L:ℝ)*a
  Q^2*θ/2*D+(Q^2*θ⁻¹/2+Q*κ⁻¹/2)*W+(Q+2*Q*κ)*δ*a+Q^2*D+
    Q^2/2*(2*S+4*(L:ℝ)*R+a*(2*P+4*q⁻¹+4*P*η⁻¹)*δ+
      P*(η+Q*ρ/2+q)*E+(2*θ+P*Q*ρ⁻¹/2)*D+(2*θ⁻¹)*W+V)

set_option maxHeartbeats 550000 in
/-- Widen the budget of a later block to a common upper bound of its width.
This permits direct counting of the final block even when it is shorter. -/
theorem blockLaplace_common_step_shell_bound (n u l L d : ℕ) (hn : 0 < n) (hd : 2*d ≤ u) (hl : l ≤ L)
    {a Q δ θ η ρ κ D W E S R V : ℝ} (ha : 0 < a) (ha' : a ≤ 1/4)
    (hQ : 0 ≤ Q) (hθ : 0 < θ) (hη : 0 < η) (hρ : 0 < ρ) (hκ : 0 < κ)
    (hδ : ((4:ℝ)^d)⁻¹ ≤ δ) (hD₀ : 0 ≤ D) (hE₀ : 0 ≤ E) (hR₀ : 0 ≤ R)
    (f : ℝ → ℝ) (hf : ∀ t ∈ Icc (1/2+a) (1/2+2*a), ((n:ℝ)^4)⁻¹ ≤ f t ∧ f t ≤ Q)
    (hD : (∫ t in (1/2+a)..(1/2+2*a), blockJumpSquare u (u-2*d) t) ≤ D)
    (hW : (∫ t in (1/2+a)..(1/2+2*a), blockJumpSquare (u+l) u t) ≤ W)
    (hE : (∫ t in (1/2+a)..(1/2+2*a), energy u t) ≤ E)
    (hE' : (∫ t in (1/2+a)..(1/2+2*a), energy (u-2*d) t) ≤ E)
    (hS : (∫ t in (1/2+a)..(1/2+2*a), blockLocalError u l d t) ≤ S)
    (hR : (∫ t in (1/2+a)..(1/2+2*a), |limitingRate t-tilt t|) ≤ R)
    (hV : (∫ t in (1/2+a)..(1/2+2*a), blockJumpSquare (u+l) u t)-
      2*(l:ℝ)*(∫ t in (1/2+a)..(1/2+2*a), tilt t) ≤ V) :
    blockShellBound 1 a (fun t => Q*|blockLinear u (u+l) t (f t)| +
      Q^2/2*|blockDelayedSquare (u-2*d) u (u+l) t (f t)-2*l*tilt t*blockGFirst u t (f t)|+
      Q^2*blockJumpSquare u (u-2*d) t)
      (blockLaplaceCommonStepBudget L a Q (((n:ℝ)^4)⁻¹) δ θ η ρ κ D W E S R V) := by
  let q := ((n:ℝ)^4)⁻¹
  let p := 4*(l:ℝ)*a
  let P := 4*(L:ℝ)*a
  let c := ((4:ℝ)^d)⁻¹
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hq : 0 < q := by dsimp [q]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hpP : p ≤ P := by
    dsimp [p,P]
    have h : (l:ℝ) ≤ L := by exact_mod_cast hl
    gcongr
  have hδ₀ : 0 ≤ δ := hc.trans hδ
  have hP : 0 ≤ P := hp.trans hpP
  let G t := blockVarianceUniformBudget u l d t q Q q p θ η ρ
  have hG : (∫ t in (1/2+a)..(1/2+2*a), G t) ≤
      2*S+4*(L:ℝ)*R+a*(2*P+4*q⁻¹+4*P*η⁻¹)*δ+
      P*(η+Q*ρ/2+q)*E+(2*θ+P*Q*ρ⁻¹/2)*D+(2*θ⁻¹)*W+V := by
    unfold G
    rw [blockVarianceUniformBudget_integral u l d q Q q p θ η ρ
      (by linarith : 1/2 ≤ 1/2+a) (by linarith : 1/2+a ≤ 1/2+2*a) (by linarith : 1/2+2*a ≤ 1)]
    have hS' := mul_le_mul_of_nonneg_left hS (show 0 ≤ (2:ℝ) by norm_num)
    have hR' : (4*(l:ℝ))*(∫ t in (1/2+a)..(1/2+2*a), |limitingRate t-tilt t|) ≤ 4*(L:ℝ)*R :=
      (mul_le_mul_of_nonneg_left hR (by positivity)).trans (by
        gcongr)
    have hWall : (1/2+2*a-(1/2+a))*( (2*p+2*q⁻¹+2*q⁻¹+4*p*η⁻¹)*c) ≤
        a*(2*P+4*q⁻¹+4*P*η⁻¹)*δ := by
      rw [show 1/2+2*a-(1/2+a) = a by ring]
      calc
        _ ≤ a*((2*P+2*q⁻¹+2*q⁻¹+4*P*η⁻¹)*δ) := by gcongr
        _ = _ := by ring
    have hE₁ : p*(η+Q*ρ/2+q/2)*(∫ t in (1/2+a)..(1/2+2*a), energy u t) ≤
        P*(η+Q*ρ/2+q/2)*E :=
      (mul_le_mul_of_nonneg_left hE (by positivity)).trans (by gcongr)
    have hE₂ : p*q/2*(∫ t in (1/2+a)..(1/2+2*a), energy (u-2*d) t) ≤ P*q/2*E :=
      (mul_le_mul_of_nonneg_left hE' (by positivity)).trans (by gcongr)
    have hD' : (2*θ+p*Q*ρ⁻¹/2)*(∫ t in (1/2+a)..(1/2+2*a), blockChangeMoment (u-2*d) u t) ≤
        (2*θ+P*Q*ρ⁻¹/2)*D :=
      (mul_le_mul_of_nonneg_left hD (by positivity)).trans (by gcongr)
    have hW' : (2*θ⁻¹)*(∫ t in (1/2+a)..(1/2+2*a), blockChangeMoment u (u+l) t) ≤ (2*θ⁻¹)*W :=
      mul_le_mul_of_nonneg_left hW (by positivity)
    have hV' : (∫ t in (1/2+a)..(1/2+2*a), blockChangeMoment u (u+l) t)-
        2*(l:ℝ)*(∫ t in (1/2+a)..(1/2+2*a), tilt t) ≤ V := hV
    nlinarith only [hS',hR',hWall,hE₁,hE₂,hD',hW',hV']
  obtain ⟨g,hgi,hg,hgb⟩ := blockLaplace_delayed_step_shell_bound n u l d hn hd ha ha' hQ hθ hη hρ hκ f hf hD hW
  refine ⟨g,hgi,hg,hgb.trans ?_⟩
  have hc' : (Q+2*Q*κ)*c*a ≤ (Q+2*Q*κ)*δ*a := by gcongr
  have hG' := mul_le_mul_of_nonneg_left hG (show 0 ≤ Q^2/2 by positivity)
  unfold blockLaplaceCommonStepBudget
  change _ ≤ Q^2*θ/2*D+(Q^2*θ⁻¹/2+Q*κ⁻¹/2)*W+(Q+2*Q*κ)*δ*a+Q^2*D+
    Q^2/2*(2*S+4*(L:ℝ)*R+a*(2*P+4*q⁻¹+4*P*η⁻¹)*δ+
      P*(η+Q*ρ/2+q)*E+(2*θ+P*Q*ρ⁻¹/2)*D+(2*θ⁻¹)*W+V)
  nlinarith only [hc',hG']

end Favard
