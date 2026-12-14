import Favard.ExteriorSummabilityIntegral

/-! Closure of the actual reciprocal-cost series on the second inverse-moment windows. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

/-- On each compact exterior interval satisfying relative-moments (1) for `p=2`, `v=0,1,2`
and (2), the unnormalized series of actual reciprocal costs is summable. The certificate
constant is exactly `2309/2000`. There is no positivity or integrability hypothesis on the
limiting rate, and no a priori bound on the costs. -/
theorem summable_recipCost_of_relative_moments {a b C H : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hC : 0 < C) (hH : 0 ≤ H) (hI : exteriorInverseMomentInput a b C)
    (hX : exteriorDifferenceMomentInput a b H) : Summable (fun k : ℕ => ∫ t in a..b, recipCost t k) := by
  obtain ⟨J,hJ,hOne⟩ := exteriorT_integral_prefix ha hab hb
  obtain ⟨K,hK,d,hTwo⟩ := exteriorT_second_moment_polynomial ha hab hb hC hI
  let V := volume.real (Ioc a b)
  have hV : 0 ≤ V := measureReal_nonneg
  let F := H/exteriorTau + C*(J+1+2*V) + C*(K*exteriorRho+V)
  have hF : 0 ≤ F := by dsimp [F]; positivity [show 0 ≤ J by linarith]
  apply summable_recipCost_of_exterior_recurrence hab (C:=3*F) (by positivity) (d+2)
  intro k hk
  let n := k+1
  let l := n/2
  let m := (n+1)/2
  have hparts : k+1=m+l := by dsimp [m,l,n]; omega
  have hl : 1 ≤ l := by dsimp [l,n]; omega
  have hm : l ≤ m := by dsimp [l,m]; omega
  have hmk : m ≤ k := by dsimp [m,n]; omega
  have hml : m ≤ l+1 := by dsimp [m,l]; omega
  let N := (k:ℝ)+1
  have hN : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  let S (j : ℕ) := ∫ t in a..b, recipCost t j
  have hS (j : ℕ) : 0 ≤ S j := intervalIntegral.integral_nonneg_of_forall hab (fun t => recipCost_nonneg t j)
  let U := 1 + ∑ j ∈ range k, S j
  have hU : 1 ≤ U := by dsimp [U]; linarith [sum_nonneg (s:=range k) (fun j _ => hS j)]
  let P := N^(d+1)*U
  have hd₁ : 1 ≤ N^(d+1) := one_le_pow₀ hN
  have hP₁ : 1 ≤ P := one_le_mul_of_one_le_of_one_le hd₁ hU
  have hPU : U ≤ P := le_mul_of_one_le_left (by linarith) hd₁
  have hPN : N ≤ P := by
    calc
      _ = N^1 := (pow_one N).symm
      _ ≤ N^(d+1) := pow_le_pow_right₀ hN (by omega)
      _ ≤ P := le_mul_of_one_le_right (by positivity) hU
  have hPd : N^d ≤ P := (pow_le_pow_right₀ hN (Nat.le_succ d)).trans (le_mul_of_one_le_right (by positivity) hU)
  have hmN : (m:ℝ)+1 ≤ N := by dsimp [N]; exact_mod_cast Nat.add_le_add_right hmk 1
  have hnN : (n:ℝ)=N := by simp [n,N]
  have hOne' : (∫ t in Ioc a b, exteriorT m t) ≤ (J+1)*P := by
    have hsum : (∑ j ∈ range m, S j) ≤ ∑ j ∈ range k, S j :=
      sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr ((mem_range.mp hj).trans_le hmk)) (fun j _ _ => hS j)
    have hsum' : (∑ j ∈ range m, S j) ≤ P := hsum.trans ((le_add_of_nonneg_left zero_le_one).trans hPU)
    apply (hOne m).trans
    change J*((m:ℝ)+1) + ∑ j ∈ range m, S j ≤ _
    linarith only [hsum',mul_le_mul_of_nonneg_left (hmN.trans hPN) (show 0 ≤ J by linarith)]
  have hTwo' : ((∫ t in Ioc a b, exteriorT m t^2)+V)/exteriorRho^l ≤ (K*exteriorRho+V)*P := by
    apply (div_le_iff₀ (by positivity : 0 < exteriorRho^l)).mpr
    have hd := (pow_le_pow_left₀ (by positivity : 0 ≤ (m:ℝ)+1) hmN d).trans hPd
    have hρ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ exteriorRho) hml
    rw [pow_succ] at hρ
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hd hK.le) hρ (by positivity : 0 ≤ exteriorRho^m) (mul_nonneg hK.le (zero_le_one.trans hP₁))
    have hv' := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hP₁ (one_le_pow₀ (by norm_num : (1:ℝ)≤exteriorRho) (n:=l))) hV
    nlinarith only [hTwo m,hh,hv']
  have hvol : ((n:ℝ)+1)*V ≤ (2*V)*P := by
    have hyn : (n:ℝ)+1 ≤ 2*P := by linarith only [hnN,hPN,hP₁]
    linarith only [mul_le_mul_of_nonneg_right hyn hV, show (2*P)*V=2*V*P by ring]
  have hint := integral_recipCost_relative_split ha hab hb hC.le hI hX hl hm hparts
  have hbracket : H/exteriorTau + C*((∫ t in Ioc a b, exteriorT m t) + ((n:ℝ)+1)*V) +
      C*((∫ t in Ioc a b, exteriorT m t^2)+V)/exteriorRho^l ≤ F*P := by
    rw [mul_div_assoc]; dsimp [F]
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hOne' hvol) hC.le,
      mul_le_mul_of_nonneg_left hTwo' hC.le,le_mul_of_one_le_right (div_nonneg hH (by norm_num : 0 ≤ exteriorTau)) hP₁]
  have hkexp : exteriorMomentBase^l ≤ exteriorMomentBase^(k/2) :=
    pow_le_pow_of_le_one exteriorMomentBase_mem.1.le exteriorMomentBase_mem.2.le (by dsimp [l,n]; omega)
  have hnfac : 2*(n:ℝ)+1 ≤ 3*N := by linarith only [hnN,hN]
  apply hint.trans
  calc
    _ ≤ ((2*(n:ℝ)+1)*exteriorMomentBase^l)*(F*P) := mul_le_mul_of_nonneg_left hbracket
      (mul_nonneg (by positivity) (pow_nonneg exteriorMomentBase_mem.1.le _))
    _ ≤ (3*N*exteriorMomentBase^(k/2))*(F*P) := mul_le_mul_of_nonneg_right
      (mul_le_mul hnfac hkexp (pow_nonneg exteriorMomentBase_mem.1.le _) (by positivity)) (mul_nonneg hF (zero_le_one.trans hP₁))
    _ = _ := by change _ = (3*F)*N^(d+2)*exteriorMomentBase^(k/2)*U; dsimp [P]; rw [pow_succ N (d+1)]; ring

end Favard
