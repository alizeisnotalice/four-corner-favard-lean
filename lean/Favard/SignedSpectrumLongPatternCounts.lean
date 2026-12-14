import Favard.SignedSpectrumLongPattern
import Favard.SignedTripleOccupancy

/-! The long-pattern estimate with a bound on the actual prefix multiplicity
and the three-quarters split of its suffix. -/
noncomputable section
open Set MeasureTheory Finset
open scoped Classical BigOperators
namespace Favard.TripleGeometry

/-- For the logarithmic-range argument, use m = ⌊3s/4⌋ and b = s-m.
Each neighborhood of the angular support only needs the actual count bound N. -/
theorem signedLongPattern_bound_for_counts : ∃ K > 0,
    ∀ (j s : ℕ) {M L N : ℝ}, 0 ≤ M → 0 ≤ L →
    ∀ {w : ℝ → ℝ} {J I : Set ℝ}, Continuous w → (∀ z, |w z| ≤ M) →
    (∀ z v, |w z-w v| ≤ L*|z-v|) → (∀ z, w z ≠ 0 → z ∈ J) →
    MeasurableSet I → I ⊆ Set.Icc (1/3:ℝ) (1/2) →
    ∀ (e₁ e₂ e₃ : Bool), (e₁ = false ∨ e₃ = false) →
    let m := 3*s/4
    let b := s-m
    let d := kernelScale m
    let T := (4:ℝ)^b
    let D := (697*N^2/2)*(4*cubicSpectrumConstant+(1+3072*Real.pi)/2)
    (∀ a ∈ J, Set.Icc (a-3*d) (a+3*d) ⊆ I) →
    (∀ z ∈ I, ∀ x, Z m (z/(1-z)) x ≤ N) →
    |signedLongPatternMean j s w e₁ e₂ e₃| ≤
      D*((T/16)*(27*(L/2+M/8)*d+2592*M*d*T)+(K*M/64)*signedMollifierRadius T) := by
  obtain ⟨K,hK,h⟩ := signedLongPattern_bound
  refine ⟨K,hK,?_⟩
  intro j s M L N hM hL w J I hw hwM hwL hwJ hI hBand e₁ e₂ e₃ he
  let m := 3*s/4
  let b := s-m
  let g := kernelScale (j+1)
  let d := kernelScale m
  let T := (4:ℝ)^b
  let D := (697*N^2/2)*(4*cubicSpectrumConstant+(1+3072*Real.pi)/2)
  let A := fun p : SignedFrozenPrefix j m => SignedPrefixActive g d (signedPrefixAxisX p) (signedPrefixAxisY p) J
  let zStar := fun p : SignedFrozenPrefix j m => zZero g (signedPrefixAxisX p) (signedPrefixAxisY p)
  change (∀ a ∈ J, Set.Icc (a-3*d) (a+3*d) ⊆ I) → (∀ z ∈ I, ∀ x, Z m (z/(1-z)) x ≤ N) →
    |signedLongPatternMean j s w e₁ e₂ e₃| ≤
      D*((T/16)*(27*(L/2+M/8)*d+2592*M*d*T)+(K*M/64)*signedMollifierRadius T)
  intro hEnlarge hN
  have hd := kernelScale_pos m
  have hJ : J ⊆ Iic (1/2:ℝ) := by
    intro a ha
    have hmem : a ∈ Set.Icc (a-3*d) (a+3*d) := ⟨by linarith only [hd],by linarith only [hd]⟩
    exact (hBand (hEnlarge a ha hmem)).2
  have hSub : I ⊆ Set.Icc (1/4:ℝ) (3/4) := by
    intro z hz
    have ht := hBand hz
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hW (p : SignedFrozenPrefix j m) (hp : A p) : spreadWindow d (zStar p) ⊆ I := by
    intro z hz
    obtain ⟨a,ha,ha'⟩ := hp.2
    change |a-zStar p| ≤ 2*d at ha'
    obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha'
    apply hEnlarge a ha
    exact ⟨by linarith only [ha₂,hz.1],by linarith only [ha₁,hz.2]⟩
  have hOcc (z : ℝ) (hz : z ∈ I) :
      (𝔼 p : SignedFrozenPrefix j m, spreadHit d (zStar p) (A p) z) ≤ 697*N^2*d^2 :=
    signedPrefix_occupancy_Z j m J (hBand hz) (hN z hz)
  have hscale : d ≤ 64*T^(-3:ℝ) := signedFreeze_scale s
  have hs : m+b = s := by dsimp [m,b]; omega
  have h' := h j m b (C := 697*N^2) hM hL (by positivity) hw hwM hwL hJ hwJ hI hSub e₁ e₂ e₃ he hscale hW hOcc
  rw [hs] at h'
  exact h'

end Favard.TripleGeometry
