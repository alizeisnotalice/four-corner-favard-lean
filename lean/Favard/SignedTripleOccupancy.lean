import Favard.SignedTripleIndependent
import Favard.SignedSpectrumSplit
import Favard.SignedTripleProjection

/-! The actual frozen prefix occupies an angle only when the independent
V and W projected starts hit two short windows. -/
noncomputable section
open Set Finset MeasureTheory
open scoped Classical BigOperators
namespace Favard.TripleGeometry

def mixedBitHit (m : ℕ) (z c width : ℝ) :=
  𝔼 p : SignedTailPair m,
    (if |mixed z (bitValue p.1.val) (bitValue p.2.val)-c| ≤ width then 1 else 0 : ℝ)

theorem signedPrefix_occupancy (j m : ℕ) {z M N : ℝ} (K : Set ℝ)
    (hM : 0 ≤ M) (hV : ∀ c, mixedBitHit m z c (20*kernelScale m) ≤ M)
    (hW : ∀ c, mixedBitHit m z c (8*kernelScale m) ≤ N) :
    let g := kernelScale (j+1)
    let d := kernelScale m
    (𝔼 p : SignedFrozenPrefix j m, spreadHit d (zZero g (signedPrefixAxisX p) (signedPrefixAxisY p))
      (SignedPrefixActive g d (signedPrefixAxisX p) (signedPrefixAxisY p) K) z) ≤ M*N := by
  let g := kernelScale (j+1)
  let d := kernelScale m
  let cv := fun (a : SignedTailPair j × SignedTailPair m) =>
    -mixed z (3-bitValue a.2.1.val) (3-bitValue a.2.2.val)
  let cw := fun (a : SignedTailPair j × SignedTailPair m) =>
    -mixed z (3-bitValue a.1.1.val-g*bitValue a.2.1.val) (3-bitValue a.1.2.val-g*bitValue a.2.2.val)
  let V := fun a (v : SignedTailPair m) => |mixed z (bitValue v.1.val) (bitValue v.2.val)-cv a| ≤ 20*d
  let W := fun a (w : SignedTailPair m) => |mixed z (bitValue w.1.val) (bitValue w.2.val)-cw a| ≤ 8*d
  let c := fun p : SignedFrozenPrefix j m => zZero g (signedPrefixAxisX p) (signedPrefixAxisY p)
  let A := fun p : SignedFrozenPrefix j m => SignedPrefixActive g d (signedPrefixAxisX p) (signedPrefixAxisY p) K
  change (𝔼 p : SignedFrozenPrefix j m, spreadHit d (c p) (A p) z) ≤ M*N
  refine spreadHit_avg_bound d z M N hM c A V W (fun a => hV (cv a)) (fun a => hW (cw a)) ?_
  intro i v w hA hz
  have hz' : |z-zZero g (signedPrefixAxisX (i,v,w)) (signedPrefixAxisY (i,v,w))| ≤ d := by
    obtain ⟨hz₁,hz₂⟩ := hz
    exact abs_le.2 ⟨by linarith only [hz₁],by linarith only [hz₂]⟩
  obtain ⟨hx,hy⟩ := signedPrefixAxis_admissible (i,v,w)
  obtain ⟨h₁,h₂⟩ := signedPrefixActive_windows (scale_bounds j).1 (scale_bounds j).2 hx hy hA hz'
  constructor
  · have he : mixed z (bitValue v.1.val) (bitValue v.2.val)-cv i =
        mixed z (signedPrefixAxisX (i,v,w)).A (signedPrefixAxisY (i,v,w)).A := by
      dsimp only [cv]
      unfold mixed signedPrefixAxisX signedPrefixAxisY Axis.A
      dsimp
      ring
    dsimp only [V]
    rw [he]
    exact h₁
  · have he : mixed z (bitValue w.1.val) (bitValue w.2.val)-cw i =
        mixed z ((signedPrefixAxisX (i,v,w)).B g) ((signedPrefixAxisY (i,v,w)).B g) := by
      dsimp only [cw]
      unfold mixed signedPrefixAxisX signedPrefixAxisY Axis.B
      dsimp
      ring
    dsimp only [W]
    rw [he]
    exact h₂

end Favard.TripleGeometry

namespace Favard.TripleGeometry

theorem signedPrefix_occupancy_Z (j m : ℕ) {z M : ℝ} (K : Set ℝ)
    (hz : z ∈ Icc (1/3:ℝ) (1/2)) (hM : ∀ x, Z m (z/(1-z)) x ≤ M) :
    let g := kernelScale (j+1)
    let d := kernelScale m
    (𝔼 p : SignedFrozenPrefix j m, spreadHit d (zZero g (signedPrefixAxisX p) (signedPrefixAxisY p))
      (SignedPrefixActive g d (signedPrefixAxisX p) (signedPrefixAxisY p) K) z) ≤
      (697*M^2)*d^2 := by
  let d := kernelScale m
  have hd : 0 < d := kernelScale_pos m
  have hV (c : ℝ) : mixedBitHit m z c (20*d) ≤ 41*d*M := by
    have h := signedBitWindow_mass m hz.1 hz.2 (c:=c) (show 0 ≤ 20*d by positivity) hM
    change mixedBitHit m z c (20*d) ≤ (2*(20*d)+d)*M at h
    exact h.trans_eq (by ring)
  have hW (c : ℝ) : mixedBitHit m z c (8*d) ≤ 17*d*M := by
    have h := signedBitWindow_mass m hz.1 hz.2 (c:=c) (show 0 ≤ 8*d by positivity) hM
    change mixedBitHit m z c (8*d) ≤ (2*(8*d)+d)*M at h
    exact h.trans_eq (by ring)
  have hM₀ : 0 ≤ M := (Z_nonneg m (z/(1-z)) 0).trans (hM 0)
  exact (signedPrefix_occupancy j m K (by positivity) hV hW).trans_eq (by ring)

end Favard.TripleGeometry
