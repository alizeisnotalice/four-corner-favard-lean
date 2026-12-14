import Favard.SignedChangeChart

/-! Quantitative control of freezing the fine pulse in the angular chart.
The two interval indicators are allowed to differ at either shell boundary. -/
noncomputable section
open MeasureTheory Set Filter
namespace Favard

/-- At the fine scale z, the fine center and radius have been removed from
the numerator and denominator in the frozen value B/D₀. -/
theorem change_freeze_displacement {B D₀ z C R b p p₀ : ℝ}
    (hb : 0 < b) (hu : b ≤ 1/8) (hz : 0 ≤ z) (hC : |C| ≤ 1) (hR : |R| ≤ 1/2)
    (h₀ : 1 ≤ D₀) (hD : 1 ≤ D₀-z*R)
    (hp : p=(B+z*C)/(D₀-z*R)) (hp₀ : p₀=B/D₀)
    (hI : p ∈ Icc b (2*b) ∨ p₀ ∈ Icc b (2*b)) : |p-p₀| ≤ 2*z := by
  have hP := (eq_div_iff (by linarith : D₀-z*R ≠ 0)).mp hp
  have hP₀ := (eq_div_iff (by linarith : D₀ ≠ 0)).mp hp₀
  have hbound {v : ℝ} (hv : v ∈ Icc b (2*b)) : |z*(C+v*R)| ≤ 2*z := by
    have hv' : |v| ≤ 1 := by rw [abs_of_nonneg (hb.le.trans hv.1)]; linarith [hv.2]
    rw [abs_mul,abs_of_nonneg hz]
    have hprod : |v*R| ≤ 1*(1/2:ℝ) := by rw [abs_mul]; gcongr
    have hsum := abs_add_le C (v*R)
    exact (mul_le_mul_of_nonneg_left (show |C+v*R| ≤ 2 by linarith only [hsum,hC,hprod]) hz).trans_eq (mul_comm _ _)
  have haux {d v : ℝ} (hd : 1 ≤ d) (h : d*(p-p₀) = z*(C+v*R)) (hv : v ∈ Icc b (2*b)) :
      |p-p₀| ≤ 2*z := by
    have he := congrArg abs h
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ d)] at he
    calc
      _ ≤ d*|p-p₀| := le_mul_of_one_le_left (abs_nonneg _) hd
      _ = _ := he
      _ ≤ _ := hbound hv
  rcases hI with h|h
  · exact haux h₀ (by linarith only [hP,hP₀]) h
  · exact haux hD (by linarith only [hP,hP₀]) h

private theorem diff_mul3 (A a B b C c : ℝ) :
    |A*B*C-a*b*c| ≤ |A-a| * |B| * |C| + |a| * |B-b| * |C| + |a| * |b| * |C-c| := by
  rw [show A*B*C-a*b*c=(A-a)*B*C+a*(B-b)*C+a*b*(C-c) by ring]
  calc
    _ ≤ |(A-a)*B*C|+|a*(B-b)*C|+|a*b*(C-c)| :=
      by linarith only [abs_add_le ((A-a)*B*C+a*(B-b)*C) (a*b*(C-c)),abs_add_le ((A-a)*B*C) (a*(B-b)*C)]
    _ = _ := by simp only [abs_mul]

/-- On the interior of the angular interval the chart integrand loses one
extra fine width. The factor sz is kept outside this inequality. -/
theorem change_freeze_interior {b z R D₀ p p₀ g g₀ : ℝ}
    (hb : 0 < b) (hu : b ≤ 1/8) (hz : 0 ≤ z) (hR : |R| ≤ 1/2)
    (hD₀ : 1 ≤ D₀) (hD : 1 ≤ D₀-z*R) (hp : p ∈ Icc b (2*b)) (hp₀ : p₀ ∈ Icc b (2*b))
    (hdist : |p-p₀| ≤ 2*z) (hg₀ : |g₀| ≤ 1) (hg : |g-g₀| ≤ |p-p₀|/b) :
    |g*p^2/(D₀-z*R)-g₀*p₀^2/D₀| ≤ 18*b*z := by
  let D := D₀-z*R
  have hDP : 0 < D := by dsimp [D]; linarith only [hD]
  have hDP₀ : 0 < D₀ := by linarith
  have hinv : |D⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (inv_nonneg.mpr hDP.le),inv_le_one₀ hDP]; exact hD
  have hinv₀ : |D₀⁻¹| ≤ 1 := by rw [abs_of_nonneg (inv_nonneg.mpr hDP₀.le),inv_le_one₀ hDP₀]; exact hD₀
  have hinvd : |D⁻¹-D₀⁻¹| ≤ z/2 := by
    have he : D⁻¹-D₀⁻¹ = z*R*D⁻¹*D₀⁻¹ := by
      field_simp [hDP.ne',hDP₀.ne']
      dsimp [D]; ring
    rw [he,abs_mul,abs_mul,abs_mul,abs_of_nonneg hz]
    calc
      _ ≤ z*(1/2:ℝ)*1*1 := by gcongr
      _ = _ := by ring
  have sqh {v : ℝ} (hv : v ∈ Icc b (2*b)) : |v^2| ≤ 4*b^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    have h := pow_le_pow_left₀ (hb.le.trans hv.1) hv.2 2
    linarith only [h]
  have sqd : |p^2-p₀^2| ≤ (2*z)*(4*b) := by
    rw [show p^2-p₀^2=(p-p₀)*(p+p₀) by ring,abs_mul,abs_of_nonneg (by linarith [hp.1,hp₀.1] : 0 ≤ p+p₀)]
    exact mul_le_mul hdist (by linarith only [hp.2,hp₀.2]) (by linarith [hp.1,hp₀.1]) (by positivity)
  have h₁ : |g-g₀| * |p^2| * |D⁻¹| ≤ (2*z/b)*(4*b^2)*1 := by
    have hg' := hg.trans (div_le_div_of_nonneg_right hdist hb.le)
    gcongr
    exact sqh hp
  have h₂ : |g₀| * |p^2-p₀^2| * |D⁻¹| ≤ 1*((2*z)*(4*b))*1 := by gcongr
  have h₃ : |g₀| * |p₀^2| * |D⁻¹-D₀⁻¹| ≤ 1*(4*b^2)*(z/2) := by
    gcongr
    exact sqh hp₀
  have hsmall : b^2*z ≤ b*z := by
    have hb₂ : b^2 ≤ b := by nlinarith [mul_nonneg hb.le (show 0 ≤ 1-b by linarith)]
    exact mul_le_mul_of_nonneg_right hb₂ hz
  change |g*p^2/D-g₀*p₀^2/D₀| ≤ _
  rw [div_eq_mul_inv,div_eq_mul_inv]
  refine (diff_mul3 _ _ _ _ _ _).trans ?_
  have hcancel : (2*z/b)*(4*b^2)*1 = 8*b*z := by field_simp; ring
  rw [hcancel] at h₁
  linarith only [h₁,h₂,h₃,hsmall]

/-- If the angular indicator changes, at least one endpoint is close to the
frozen root, and hence it localizes the fine word start. -/
theorem change_freeze_cross_boundary {p p₀ u v z : ℝ}
    (hdist : |p-p₀| ≤ 2*z) (h : ¬(p ∈ Ioc u v ↔ p₀ ∈ Ioc u v)) :
    |p₀-u| ≤ 2*z ∨ |p₀-v| ≤ 2*z := by
  have hd := abs_le.mp hdist
  by_cases h1 : p ∈ Ioc u v
  · have hm : p₀ ∉ Ioc u v := fun hm => h ⟨fun _ => hm,fun _ => h1⟩
    by_cases lo : p₀ ≤ u
    · exact Or.inl (abs_le.mpr ⟨by linarith [h1.1],by linarith⟩)
    · have hi : v < p₀ := lt_of_not_ge (fun hv => hm ⟨lt_of_not_ge lo,hv⟩)
      exact Or.inr (abs_le.mpr ⟨by linarith,by linarith [h1.2]⟩)
  · have hm : p₀ ∈ Ioc u v := by by_contra hh; exact h ⟨fun hp => (h1 hp).elim, fun hp => (hh hp).elim⟩
    by_cases lo : p ≤ u
    · exact Or.inl (abs_le.mpr ⟨by linarith [hm.1],by linarith⟩)
    · have hi : v < p := lt_of_not_ge (fun hv => h1 ⟨lt_of_not_ge lo,hv⟩)
      exact Or.inr (abs_le.mpr ⟨by linarith,by linarith [hm.2]⟩)

end Favard
