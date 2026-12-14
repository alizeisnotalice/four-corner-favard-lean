import Favard.LaggedActiveOpposing
import Favard.LaggedFlatBounds

/-! The actual lower cutoff from the spatial certificate on the whole delayed range. -/

noncomputable section
open Set
namespace Favard

abbrev laggedLowerCap : ℝ := 320*(2:ℝ)^48

theorem laggedFlatLowerCertificate {U : ℝ}
    (hu : U ∈ Icc (13821/18432:ℝ) (13827/18432)) :
    LaggedLowerCertificate U LaggedSpatial.flatLower 1 laggedLowerCap := by
  have hu' : U ∈ Icc (2879/3840:ℝ) (2881/3840) :=
    ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
  refine ⟨by norm_num,
    fun x => (LaggedSpatial.flatLower_support_comparison (x := x)).1,
    fun x => (LaggedSpatial.flatLower_support_comparison (x := x)).2,
    ?_,?_⟩
  · intro x hx
    exact LaggedSpatial.flatLower_positive (by linarith only [hx])
  · intro x hx
    rw [laggedTiltedTransfer_flat]
    exact LaggedSpatial.flatLower_bound hu' hx

theorem laggedActive_flatLower_le {B : Set ℝ} {w : ℝ}
    (hw : 3*w ∈ Icc (13821/18432:ℝ) (13827/18432))
    (hB : ∀ z ∈ B, 3*z ∈ Icc (13821/18432:ℝ) (13827/18432))
    (P : List ℝ) (hP : ∀ h ∈ P, 0 ≤ h ∧ h ≤ 192)
    (hbin : ∀ z ∈ B, |z-w| ≤ 1/((4:ℝ)^P.length*2048)) :
    laggedActiveMass B P ≤ 73*laggedMixedTest (3*w) P LaggedSpatial.flatLower := by
  simpa only [one_mul] using (laggedFlatLowerCertificate hw).active_le hB P hP hbin

theorem laggedActive_flat_append_lower {w : ℝ}
    (hw : 3*w ∈ Icc (13821/18432:ℝ) (13827/18432)) (P : List ℝ)
    (hP : ∀ h ∈ P, 0 ≤ h ∧ h ≤ 192) (b : ℕ) :
    laggedFlatDecay^b * laggedMixedTest (3*w) P tent ≤
      73*laggedLowerCap*laggedMixedTest (3*w) (P ++ List.replicate b 0) tent := by
  simpa only [one_mul] using (laggedFlatLowerCertificate hw).append_flat_lower hw P hP b

theorem laggedTent_flatLower_compare {w : ℝ}
    (hw : 3*w ∈ Icc (13821/18432:ℝ) (13827/18432)) (P : List ℝ)
    (hP : ∀ h ∈ P, 0 ≤ h ∧ h ≤ 192) :
    laggedMixedTest (3*w) P tent ≤ 73*laggedMixedTest (3*w) P LaggedSpatial.flatLower ∧
      laggedMixedTest (3*w) P LaggedSpatial.flatLower ≤ laggedLowerCap*laggedMixedTest (3*w) P tent :=
  ⟨by simpa only [one_mul] using (laggedFlatLowerCertificate hw).tent_le_test hw P hP,
    (laggedFlatLowerCertificate hw).test_le_tent P⟩

theorem laggedActive_opposing_le {B : Set ℝ} {w h μ M : ℝ} {G : ℝ → ℝ}
    (cert : LaggedUpperCertificate (3*w) h μ G M)
    (hw : 3*w ∈ Icc (13821/18432:ℝ) (13827/18432))
    (hB : ∀ z ∈ B, 3*z ∈ Icc (13821/18432:ℝ) (13827/18432))
    (hh : h ≤ 0) (P : List ℝ) (hP : ∀ j ∈ P, 0 ≤ j ∧ j ≤ 192) (b : ℕ)
    (hbin : ∀ z ∈ B, |z-w| ≤ 1/((4:ℝ)^(P++List.replicate b h).length*2048)) :
    laggedActiveMass B (P++List.replicate b h) ≤
      (73*laggedLowerCap+949*M*laggedLowerCap^2)*μ^b*laggedMixedTest (3*w) P tent := by
  simpa only [one_pow,mul_one,one_mul] using
    cert.opp_active_le (laggedFlatLowerCertificate hw) hw hB hh P hP b hbin

end Favard
