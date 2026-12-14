import Favard.Basic

/-! Exact symmetries of the linear images. Neither measurability of an image
nor disposal of boundary points is needed in these identities. -/
noncomputable section
open MeasureTheory Set

namespace Favard

theorem mem_projected_iff {n : ℕ} {a b t : ℝ} :
    t ∈ projected n a b ↔ ∃ x ∈ cantor n, ∃ y ∈ cantor n, a * x + b * y = t := by
  constructor
  · rintro ⟨⟨x,y⟩, ⟨hx,hy⟩, he⟩
    exact ⟨x,hx,y,hy,he⟩
  · rintro ⟨x,hx,y,hy,he⟩
    exact ⟨(x,y), ⟨hx,hy⟩, he⟩

theorem projected_swap (n : ℕ) (a b : ℝ) : projected n a b = projected n b a := by
  ext t
  rw [mem_projected_iff, mem_projected_iff]
  constructor <;> rintro ⟨x,hx,y,hy,rfl⟩ <;> exact ⟨y,hy,x,hx,add_comm _ _⟩

theorem projLength_swap (n : ℕ) (a b : ℝ) : projLength n a b = projLength n b a :=
  congrArg volume.real (projected_swap n a b)

theorem projected_scale (n : ℕ) (a b r : ℝ) :
    projected n (r*a) (r*b) = (fun x : ℝ => r*x) '' projected n a b := by
  unfold projected
  rw [Set.image_image]
  congr 1
  funext p
  ring

theorem length_scale (s : Set ℝ) (r : ℝ) :
    volume.real ((fun x : ℝ => r*x) '' s) = |r| * volume.real s := by
  by_cases h : r = 0
  · subst r
    have hs : (fun x : ℝ => (0:ℝ)*x) '' s ⊆ ({0} : Set ℝ) := by
      rintro _ ⟨x,_,rfl⟩
      simp
    have hz := measure_mono (μ := volume) hs
    simp only [measure_singleton, nonpos_iff_eq_zero] at hz
    rw [Measure.real, hz, ENNReal.toReal_zero, abs_zero, zero_mul]
  · have he : (fun x : ℝ => r*x) '' s = (fun x : ℝ => r⁻¹*x) ⁻¹' s := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        simpa [Set.mem_preimage, inv_mul_cancel_left₀ h] using hx
      · intro hy
        exact ⟨r⁻¹*y, hy, mul_inv_cancel_left₀ h y⟩
    rw [he, Measure.real, Real.volume_preimage_mul_left (inv_ne_zero h), inv_inv,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    rfl

theorem projLength_scale (n : ℕ) (a b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    projLength n (r*a) (r*b) = r * projLength n a b := by
  unfold projLength
  rw [projected_scale, length_scale, abs_of_nonneg hr]

theorem projLength_neg_left_of_reflection (n : ℕ)
    (href : ∀ x ∈ cantor n, 1 - x ∈ cantor n) (a b : ℝ) :
    projLength n (-a) b = projLength n a b := by
  have he : projected n (-a) b = (fun x : ℝ => a + x) ⁻¹' projected n a b := by
    ext t
    rw [Set.mem_preimage, mem_projected_iff, mem_projected_iff]
    constructor
    · rintro ⟨x,hx,y,hy,rfl⟩
      exact ⟨1-x,href x hx,y,hy,by ring⟩
    · rintro ⟨x,hx,y,hy,h⟩
      exact ⟨1-x,href x hx,y,hy,by linarith⟩
  unfold projLength Measure.real
  rw [he, measure_preimage_add]

end Favard
