import Favard.SignedTripleChart

/-! The active prefix event contains the support of the exact and frozen
integrands. The height estimates hold uniformly in the split distance. -/
noncomputable section
open Set
namespace Favard.TripleGeometry

private theorem variationBound {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1/4)
    {x y : Axis} (hx : x.Admissible g) (hy : y.Admissible g)
    {tx ty : Tail} (htx : tx.Unit) (hty : ty.Unit) :
    |firstVariation g x y tx ty| ≤ 4 := by
  obtain ⟨_,hz,hr,hα⟩ := parameter_bounds hg hg' hx hy
  have h (u v : ℝ) (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) :
      |mixed (zZero g x y) u v| ≤ 1 := by
    rw [abs_le]
    have hz₀ : 0 ≤ zZero g x y := by linarith only [hz.1]
    have hz₁ : 0 ≤ 1-zZero g x y := by linarith only [hz.2]
    unfold mixed
    exact ⟨by linarith only [mul_nonneg hz₁ hu.1,mul_le_of_le_one_right hz₀ hv.2,hz.2],
      by linarith only [mul_le_of_le_one_right hz₁ hu.2,mul_nonneg hz₀ hv.1,hz.1]⟩
  have hu := h tx.U ty.U htx.1 hty.1
  have hv := h tx.V ty.V htx.2.1 hty.2.1
  have hw := h tx.W ty.W htx.2.2 hty.2.2
  have hb : |1-g*r g x y| ≤ 1 := by
    rw [abs_of_nonneg (by linarith only [hα.2])]
    linarith only [hα.1]
  have hc : |r g x y| ≤ 2 := by
    rw [abs_of_nonneg (by linarith only [hr.1])]
    exact hr.2
  unfold firstVariation
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_sub _ _) le_rfl).trans
  rw [abs_mul,abs_mul]
  have hu' := mul_le_mul hb hu (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have hw' := mul_le_mul hc hw (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  linarith only [hu',hw',hv]

theorem signedPrefixActive_of_actual {g q d : ℝ} (hg : 0 < g) (hg' : g ≤ 1/4)
    (hq : 0 < q) (hqd : q ≤ d) (hd' : d ≤ 1)
    {x y : Axis} {tx ty : Tail} (hx : x.Admissible g) (hy : y.Admissible g)
    (htx : tx.Unit) (hty : ty.Unit) (hx' : (x.append d tx).Admissible g) (hy' : (y.append d ty).Admissible g)
    {K : Set ℝ} {v : ℝ × ℝ} (hv : v ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
    (hz : angle g q (x.append d tx) (y.append d ty) v ∈ K)
    (hm : middle g q (x.append d tx) (y.append d ty) v ∈ Icc 0 1) :
    SignedPrefixActive g d x y K := by
  have hd := hq.le.trans hqd
  obtain ⟨hangle,_,_⟩ := chartFreeze_differences hg hg' hq hqd hx hy htx hty hx' hy' hv
  refine ⟨?_,_,hz,hangle⟩
  have ht := collision_height hg hg' hq hx' hy' hv hm
  have herror := (uniform_linearization hg hg' hd x y tx ty hx hy htx hty hx' hy').1
  have hvar := variationBound hg hg' hx hy htx hty
  have hv' : |d*firstVariation g x y tx ty| ≤ d*4 := by
    rw [abs_mul,abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_left hvar hd
  have hd2 : d^2 ≤ d := by nlinarith only [mul_nonneg hd (sub_nonneg.mpr hd')]
  have ha := abs_sub (H g (x.append d tx) (y.append d ty)) (d*firstVariation g x y tx ty)
  have hb := abs_sub (H g (x.append d tx) (y.append d ty)-d*firstVariation g x y tx ty)
      (H g (x.append d tx) (y.append d ty)-H g x y-d*firstVariation g x y tx ty)
  rw [show H g (x.append d tx) (y.append d ty)-d*firstVariation g x y tx ty -
      (H g (x.append d tx) (y.append d ty)-H g x y-d*firstVariation g x y tx ty) = H g x y by ring] at hb
  linarith only [ht,herror,hv',hd2,ha,hb,hqd,hd]

theorem signedPrefixActive_of_frozen {g q d : ℝ} (hg : 0 < g) (hg' : g ≤ 1/4)
    (hq : 0 < q) (hqd : q ≤ d) {x y : Axis} {tx ty : Tail}
    (hx : x.Admissible g) (hy : y.Admissible g) (htx : tx.Unit) (hty : ty.Unit)
    {K : Set ℝ} (hz : zZero g x y ∈ K)
    {v : ℝ × ℝ} (hv : v ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
    (hm : frozenMiddle g q d x y tx ty v ∈ Icc 0 1) :
    SignedPrefixActive g d x y K := by
  have hd := hq.le.trans hqd
  refine ⟨?_,zZero g x y,hz,by simp; positivity⟩
  let α := g*r g x y
  have hα : α ∈ Ioc 0 (1/2) := (parameter_bounds hg hg' hx hy).2.2.2
  have havg : (1-α)*v.1+α*v.2 ∈ Icc 0 1 := by
    have hn : 0 ≤ 1-α := by linarith only [hα.2]
    exact ⟨add_nonneg (mul_nonneg hn hv.1.1) (mul_nonneg hα.1.le hv.2.1),
      by linarith only [mul_le_of_le_one_right hn hv.1.2,mul_le_of_le_one_right hα.1.le hv.2.2]⟩
  have hid : (H g x y+d*firstVariation g x y tx ty)/q =
      ((1-α)*v.1+α*v.2)-frozenMiddle g q d x y tx ty v := by
    unfold frozenMiddle middle
    dsimp [α]
    ring
  have hh : |H g x y+d*firstVariation g x y tx ty| ≤ q := by
    have ha : |(H g x y+d*firstVariation g x y tx ty)/q| ≤ 1 := by
      rw [hid,abs_le]
      exact ⟨by linarith only [havg.1,hm.2],by linarith only [havg.2,hm.1]⟩
    rwa [abs_div,abs_of_pos hq,div_le_iff₀ hq,one_mul] at ha
  have hvar := variationBound hg hg' hx hy htx hty
  have hv' : |d*firstVariation g x y tx ty| ≤ d*4 := by
    rw [abs_mul,abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_left hvar hd
  have ht := abs_sub (H g x y+d*firstVariation g x y tx ty) (d*firstVariation g x y tx ty)
  rw [add_sub_cancel_right] at ht
  linarith only [ht,hh,hv',hqd,hd]

end Favard.TripleGeometry
