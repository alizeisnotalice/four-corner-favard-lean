import Favard.SignedTripleMainShell
import Favard.SignedTripleScales

/-! The logarithmic short-suffix cutoff in the physical third-moment estimate. -/
noncomputable section
open MeasureTheory Set
namespace Favard.SignedTripleMain
open TripleGeometry TriplePatterns

/-- The separated chart decay of equation (9) gives the physical moment bound
of equation (1), with only the actual short and separated estimates as inputs. -/
theorem shellMoment_le_from_chart_decay (n i S : ℕ) (hn : 1 ≤ n) (hi : i ≤ n)
    {a M C : ℝ} (ha : 0 < a) (ha' : a ≤ 1/32) (haInv : (n:ℝ)⁻¹ ≤ a)
    (hS : 8192*Real.log (n:ℝ)/Real.log 4 ≤ (S:ℝ)) (hM : 1 ≤ M) (hC : 0 ≤ C)
    (hshort : ∀ z ∈ enlargedShell a, signedAngularWeight a z ≠ 0 →
      ∀ x, Z (min i S) (bandSlope z) x ≤ M)
    (hLong : ∀ (j s : ℕ), S ≤ s → ∀ e f h,
      (e = false ∨ h = false) →
        |signedLongPatternMean j s (signedAngularWeight a) e f h| ≤
          C*a⁻¹^2*(4:ℝ)^(-(s:ℝ)/512)) :
    (∫ t in Ioc (1/2+a) (1/2+2*a), ∫ x, |signedChange i t x|^3)/a ≤
      (48+48*C)*a+16000000*M*i*a^3 := by
  let l := min i S
  let q := i-l
  let E := C*a⁻¹^2*(4:ℝ)^(-(S:ℝ)/512)
  have hEq : l+q=i := Nat.add_sub_of_le (min_le_left _ _)
  have hE : 0 ≤ E := by unfold E; positivity
  have hchart (hq : 0 < q) (j s : ℕ) (hs : l ≤ s) (e f h : Bool) (he : e = false ∨ h = false) :
      |signedLongPatternMean j s (signedAngularWeight a) e f h| ≤ E := by
    have hls : l = S := by
      unfold l q at *
      omega
    have hss : S ≤ s := by simpa only [hls] using hs
    have hsR : (S:ℝ) ≤ s := by exact_mod_cast hss
    have hpow : (4:ℝ)^(-(s:ℝ)/512) ≤ (4:ℝ)^(-(S:ℝ)/512) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hsR])
    exact (hLong j s hss e f h he).trans
      (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hqR : (q:ℝ) ≤ n+1 := by
    have hqi : q ≤ i := Nat.sub_le ..
    have hqn : (q:ℝ) ≤ n := by exact_mod_cast hqi.trans hi
    linarith only [hqn]
  have htotal := signed_triple_long_pattern_total hnR haInv hS
  have hEtotal : 12*(q:ℝ)^2*E ≤ 48*C*(n:ℝ)^(-12:ℝ) := by
    calc
      _ ≤ 12*((n:ℝ)+1)^2*E := by gcongr
      _ = C*(12*((n:ℝ)+1)^2*a⁻¹^2*(4:ℝ)^(-(S:ℝ)/512)) := by unfold E; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left htotal hC).trans_eq (by ring)
  have haPow : (n:ℝ)^(-12:ℝ) ≤ a := by
    calc
      _ ≤ (n:ℝ)^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
      _ ≤ _ := Real.rpow_neg_one _ ▸ haInv
  have hshell := shellMoment_le q l ha ha' hM hE hshort hchart
  have hCast : (l:ℝ)+(q:ℝ)=i := by exact_mod_cast hEq
  rw [hEq,hCast] at hshell
  have hpay := hEtotal.trans (mul_le_mul_of_nonneg_left haPow (by positivity : 0 ≤ 48*C))
  exact hshell.trans (by linarith only [hpay])

end Favard.SignedTripleMain
