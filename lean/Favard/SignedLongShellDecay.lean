import Favard.SignedSpectrumLongPatternCounts
import Favard.SignedTripleShell
import Favard.SignedTripleScales
import Favard.SignedShortScale
import Favard.SignedAngularWeight

/-! The actual shell weight in the separated signed-pattern estimate. -/
noncomputable section
open Set
namespace Favard
open TripleGeometry

private theorem signedPrefixDepth_bounds (s : ℕ) :
    let m := 3*s/4
    (3*(s:ℝ)/4-1 ≤ (m:ℝ)) ∧ ((m:ℝ) ≤ 3*(s:ℝ)/4) := by
  let m := 3*s/4
  have h1 : 4*m ≤ 3*s := by
    simpa [m, Nat.mul_comm] using Nat.div_mul_le_self (3*s) 4
  have h2 : 3*s < 4*(m+1) := by
    unfold m
    omega
  have h1' : 4*(m:ℝ) ≤ 3*(s:ℝ) := by exact_mod_cast h1
  have h2' : 3*(s:ℝ) < 4*((m:ℝ)+1) := by exact_mod_cast h2
  exact ⟨by linarith only [h2'],by linarith only [h1']⟩

private theorem signedPrefixScale_rpow (m : ℕ) : kernelScale m = (4:ℝ)^(-(m:ℝ)) := by
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4), Real.rpow_natCast, ← inv_pow]
  norm_num [kernelScale]

private theorem signedPrefixScale_small {n s : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : (n:ℝ)⁻¹ ≤ a) (hs : signedShortDepth n ≤ s) :
    kernelScale (3*s/4) ≤ a/30 := by
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let y := Real.log (n:ℝ)/Real.log 4
  have hy : 1/2 ≤ y := by
    apply (le_div_iff₀ hl4).2
    have hl2 := Real.log_le_log (by norm_num : (0:ℝ) < 2) hnR
    have he := Real.log_pow (2:ℝ) 2
    norm_num at he
    linarith only [hl2,he]
  have hs' : 8192*y ≤ (s:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hs)
  have hm : y+3 ≤ ((3*s/4:ℕ):ℝ) := by
    linarith only [hy,hs',(signedPrefixDepth_bounds s).1]
  have hpow : (4:ℝ)^(-y) = (n:ℝ)⁻¹ := by
    have he : Real.log 4 * -y = -Real.log (n:ℝ) := by
      dsimp [y]
      field_simp
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 4), he, Real.exp_neg, Real.exp_log hn₀]
  calc
    _ = (4:ℝ)^(-((3*s/4:ℕ):ℝ)) := signedPrefixScale_rpow _
    _ ≤ (4:ℝ)^(-y + -3) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hm])
    _ = (n:ℝ)⁻¹/64 := by
      rw [Real.rpow_add (by norm_num : (0:ℝ)<4), hpow]
      norm_num
      ring
    _ ≤ a/30 := by
      have hi : 0 < (n:ℝ)⁻¹ := by positivity
      linarith only [ha,hi]

/-- The normalized long signed-pattern means on the actual shell decay
uniformly in the first depth and the signed digit pattern. -/
theorem signedLongPattern_shell_decay : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ), 2 ≤ n → ∀ a : ℝ, (n:ℝ)⁻¹ ≤ a → a ≤ 1/32 →
      a ≤ 1/(14*(4:ℝ)^signedShellBlockLength (1/4096)) →
      ∀ (j s : ℕ), signedShortDepth n ≤ s → ∀ (e f h : Bool), (e=false ∨ h=false) →
        |signedLongPatternMean j s (signedAngularWeight a) e f h| ≤
          C*a⁻¹^2*(4:ℝ)^(-(s:ℝ)/512) := by
  obtain ⟨K,hK,hLip⟩ := signedAngularWeight_lipschitz
  obtain ⟨F,hF,hChart⟩ := signedLongPattern_bound_for_counts
  let U := 1394*(4*cubicSpectrumConstant+(1+3072*Real.pi)/2)
  let B := 27*(K/2+1/2)+10368+F
  have hU : 0 ≤ U := by dsimp [U]; positivity [cubicSpectrumConstant_pos, Real.pi_pos]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨65*U*B,by positivity,?_⟩
  intro n hn a haInv haMax haSmall j s hs e f h he
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ha : 0 < a := (inv_pos.mpr hn₀).trans_le haInv
  let m := 3*s/4
  let b := s-m
  let d := kernelScale m
  let T := (4:ℝ)^b
  let v := (4:ℝ)^((1/4096:ℝ)*(m:ℝ))
  let σ := signedMollifierRadius T
  have hd : 0 < d := kernelScale_pos _
  have hT : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  have hσ : 0 ≤ σ := by dsimp [σ,signedMollifierRadius]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hM : 4/a ≤ 4*a⁻¹^2 := by
    have ha1 : a ≤ 1 := by linarith only [haMax]
    have hi : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 ha1
    rw [div_eq_mul_inv,pow_two]
    nlinarith only [mul_nonneg (by positivity : 0 ≤ a⁻¹) (sub_nonneg.mpr hi)]
  have hW (z : ℝ) (hz : signedAngularWeight a z ≠ 0) :
      z ∈ signedShellSupportInterval a := by
    by_contra hbad
    exact hz (signedAngularWeight_eq_zero ha hbad)
  obtain ⟨hI,hBand,hSpread,hCount⟩ :=
    signedShellSpreadInputs m ha.le (by linarith only [haMax])
      (by norm_num : 0 < (1/4096:ℝ)) haSmall (signedPrefixScale_small hn haInv hs)
      (Subset.rfl : signedShellSupportInterval a ⊆ signedShellSupportInterval a)
  have hbound := hChart j s (M := 4/a) (L := K/a^2) (N := 2*v)
    (by positivity) (by positivity)
    (continuous_signedAngularWeight a)
    (fun z => by rw [abs_of_nonneg (signedAngularWeight_nonneg ha z)]; exact signedAngularWeight_le ha z)
    (hLip a ha) hW hI hBand e f h he hSpread hCount
  change _ ≤ ((697*(2*v)^2/2)*(4*cubicSpectrumConstant+(1+3072*Real.pi)/2)) *
    ((T/16)*(27*(K/a^2/2+(4/a)/8)*d+2592*(4/a)*d*T)+(F*(4/a)/64)*σ) at hbound
  have hL : K/a^2 = K*a⁻¹^2 := by rw [div_eq_mul_inv,inv_pow]
  rw [hL] at hbound
  have hfirst :
      (T/16)*(27*(K*a⁻¹^2/2+(4/a)/8)*d+2592*(4/a)*d*T) ≤
        (27*(K/2+1/2)+10368)*a⁻¹^2*(d*T^2) := by
    calc
      _ ≤ T*(27*(K*a⁻¹^2/2+(4*a⁻¹^2)/8)*d*T+2592*(4*a⁻¹^2)*d*T) := by
        apply mul_le_mul
        · linarith only [hT₀]
        · apply add_le_add
          · calc
              _ ≤ 27*(K*a⁻¹^2/2+(4*a⁻¹^2)/8)*d := by gcongr
              _ ≤ _ := le_mul_of_one_le_right (by positivity) hT
          · gcongr
        · positivity
        · exact hT₀
      _ = _ := by ring
  have hsecond : (F*(4/a)/64)*σ ≤ F*a⁻¹^2*σ := by
    calc
      _ ≤ (F*(4*a⁻¹^2)/64)*σ := by gcongr
      _ ≤ _ := by
        have hnon : 0 ≤ F*a⁻¹^2*σ := by positivity
        nlinarith only [hnon]
  have hsum := add_le_add hfirst hsecond
  have hscalar :
      (T/16)*(27*(K*a⁻¹^2/2+(4/a)/8)*d+2592*(4/a)*d*T)+(F*(4/a)/64)*σ
        ≤ B*a⁻¹^2*(d*T^2+σ) := by
    apply hsum.trans
    dsimp [B]
    have hx : 0 ≤ (27*(K/2+1/2)+10368)*a⁻¹^2*σ := by positivity
    have hy : 0 ≤ F*a⁻¹^2*(d*T^2) := by positivity
    nlinarith only [hx,hy]
  have hmb : (m:ℝ)+(b:ℝ)=(s:ℝ) := by
    have hm : m ≤ s := by unfold m; omega
    exact_mod_cast Nat.add_sub_of_le hm
  have hscalarDecay : v^2*(d*T^2+σ) ≤ 65*(4:ℝ)^(-(s:ℝ)/512) := by
    have hv2 : v^2 = (4:ℝ)^(2*(1/4096:ℝ)*(m:ℝ)) := by
      rw [pow_two]
      dsimp [v]
      rw [← Real.rpow_add (by norm_num : (0:ℝ)<4)]
      congr 1
      ring
    have hσeq : σ = (4:ℝ)^(-(b:ℝ)/64) := by
      dsimp [σ,signedMollifierRadius,T]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 4)]
      congr 1
      ring
    rw [hv2,show d = (4:ℝ)^(-(m:ℝ)) from signedPrefixScale_rpow m,
      show T = (4:ℝ)^((b:ℝ)) from (Real.rpow_natCast 4 b).symm,hσeq]
    exact signed_triple_scale_decay (by positivity) hmb
      (signedPrefixDepth_bounds s).1 (signedPrefixDepth_bounds s).2
  have hD : (697*(2*v)^2/2)*(4*cubicSpectrumConstant+(1+3072*Real.pi)/2) = U*v^2 := by
    dsimp [U]
    ring
  rw [hD] at hbound
  calc
    _ ≤ U*v^2*(B*a⁻¹^2*(d*T^2+σ)) :=
      hbound.trans (mul_le_mul_of_nonneg_left hscalar (by positivity))
    _ = U*B*a⁻¹^2*(v^2*(d*T^2+σ)) := by ring
    _ ≤ U*B*a⁻¹^2*(65*(4:ℝ)^(-(s:ℝ)/512)) :=
      mul_le_mul_of_nonneg_left hscalarDecay (by positivity)
    _ = _ := by ring

end Favard
