import Favard.SignedTripleMainBudget
import Favard.SignedAngularWeight
import Favard.SignedSpectrumLongPatternCounts

/-! Equation (1) in the physical slope shell under the short count and uniform
long-chart inputs. The angular smoothing and transport use the actual weight. -/
noncomputable section
open MeasureTheory Set
namespace Favard.SignedTripleMain
open TripleGeometry TriplePatterns

theorem shellMoment_le (q l : ℕ) {a M E : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1/32) (hM : 1 ≤ M) (hE : 0 ≤ E)
    (hshort : ∀ z ∈ enlargedShell a, signedAngularWeight a z ≠ 0 →
      ∀ x, Z l (bandSlope z) x ≤ M)
    (hLong : 0 < q → ∀ (j s : ℕ), l ≤ s → ∀ e f h,
      (e = false ∨ h = false) →
        |signedLongPatternMean j s (signedAngularWeight a) e f h| ≤ E) :
    (∫ t in Ioc (1/2+a) (1/2+2*a), ∫ x, |signedChange (l+q) t x|^3)/a ≤
      48*a+16000000*M*((l+q):ℝ)*a^3+12*(q:ℝ)^2*E := by
  let W := signedAngularWeight a
  have h₁ (z : ℝ) : 0 ≤ W z := signedAngularWeight_nonneg ha z
  have h₂ (z : ℝ) : W z ≤ 4/a := signedAngularWeight_le ha z
  have hSupp (z : ℝ) (hz : z ∉ enlargedShell a) : W z=0 :=
    signedAngularWeight_eq_zero ha hz
  have hS : ∀ z ∉ Icc (1/3:ℝ) (1/2), W z=0 :=
    fun z hz => hSupp z (fun hz' => hz (enlargedShell_sub ha.le ha' hz'))
  have hI := integrable_weightedMoment (l+q) (W := W) (measurable_signedAngularWeight a) hS
    (fun z => by rw [abs_of_nonneg (h₁ z)]; exact h₂ z)
  have ha'' : a ≤ 1/12 := ha'.trans (by norm_num)
  have htrans := signedAngularWeight_transport ha ha'' (fun t => ∫ x, |signedChange (l+q) t x|^3)
    (fun _ => integral_nonneg fun _ => by positivity) hI
  have h := angularMoment_enlarged_shell q l ha ha' (U := 4) (by norm_num) hM hE
    (measurable_signedAngularWeight a) (fun z _ => ⟨h₁ z,h₂ z⟩) hSupp hshort hLong
  exact (htrans.trans h).trans_eq (by ring)

end Favard.SignedTripleMain
