import Favard.TripleGeometry

/-! The actual signed chart, its frozen middle argument, and the two strip
conditions forced by every active prefix. -/
noncomputable section
open Set
namespace Favard.TripleGeometry

def chartPulseParameter (z : ℝ) : ℝ := (3*z-1)/2

def frozenMiddle (g q d : ℝ) (x y : Axis) (tx ty : Tail) (v : ℝ × ℝ) :=
  middle g q x y v - d/q * firstVariation g x y tx ty

def SignedPrefixActive (g d : ℝ) (x y : Axis) (K : Set ℝ) : Prop :=
  |H g x y| ≤ 12*d ∧ ∃ z ∈ K, |z-zZero g x y| ≤ 2*d

private theorem unit_diff {v : ℝ × ℝ} (hv : v ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :
    |v.2-v.1| ≤ 1 := by
  rw [abs_le]
  exact ⟨by linarith only [hv.2.1,hv.1.2],by linarith only [hv.2.2,hv.1.1]⟩

theorem chartAngle_dist {g q : ℝ} (hg : 0 < g) (hg' : g ≤ 1/4) (hq : 0 ≤ q)
    {x y : Axis} (hx : x.Admissible g) (hy : y.Admissible g) {v : ℝ × ℝ}
    (hv : v ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :
    |angle g q x y v-zZero g x y| ≤ q := by
  have hS := (parameter_bounds hg hg' hx hy).1.1
  have hSp : 0 < S g x y := by linarith only [hS]
  have hScale : angleScale g q x y ≤ q := by
    unfold angleScale
    apply (div_le_iff₀ hSp).2
    exact mul_le_mul_of_nonneg_right (by linarith only [hg',hS]) hq |>.trans_eq (mul_comm _ _)
  have hScale₀ : 0 ≤ angleScale g q x y := div_nonneg (mul_nonneg hg.le hq) hSp.le
  unfold angle
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hScale₀]
  exact (mul_le_of_le_one_right hScale₀ (unit_diff hv)).trans hScale

theorem chartFreeze_differences {g q d : ℝ} (hg : 0 < g) (hg' : g ≤ 1/4)
    (hq : 0 < q) (hqd : q ≤ d) {x y : Axis} {tx ty : Tail}
    (hx : x.Admissible g) (hy : y.Admissible g) (htx : tx.Unit) (hty : ty.Unit)
    (hx' : (x.append d tx).Admissible g) (hy' : (y.append d ty).Admissible g) {v : ℝ × ℝ}
    (hv : v ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :
    let X := x.append d tx
    let Y := y.append d ty
    |angle g q X Y v-zZero g x y| ≤ 2*d ∧
    |chartPulseParameter (angle g q X Y v)-chartPulseParameter (zZero g x y)| ≤ 3*d ∧
    |middle g q X Y v-frozenMiddle g q d x y tx ty v| ≤ 8*d*(d/q) := by
  let X := x.append d tx
  let Y := y.append d ty
  have hd := hq.le.trans hqd
  obtain ⟨hH,hz,_,hr,_⟩ := uniform_linearization hg hg' hd x y tx ty hx hy htx hty hx' hy'
  change |H g X Y-H g x y-d*firstVariation g x y tx ty| ≤ 6*d^2 at hH
  change |zZero g X Y-zZero g x y| ≤ d at hz
  change |g*r g X Y-g*r g x y| ≤ 2*d at hr
  have hnear : |angle g q X Y v-zZero g x y| ≤ 2*d :=
    (abs_sub_le _ (zZero g X Y) _).trans (by linarith only [hz,chartAngle_dist hg hg' hq.le hx' hy' hv,hqd])
  refine ⟨hnear,?_,?_⟩
  · unfold chartPulseParameter
    rw [show (3*angle g q X Y v-1)/2 - (3*zZero g x y-1)/2 =
      (3/2)*(angle g q X Y v-zZero g x y) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/2)]
    linarith only [hnear]
  · change |middle g q X Y v-frozenMiddle g q d x y tx ty v| ≤ _
    rw [show middle g q X Y v-frozenMiddle g q d x y tx ty v =
      (g*r g X Y-g*r g x y)*(v.2-v.1) -
        (H g X Y-H g x y-d*firstVariation g x y tx ty)/q by unfold frozenMiddle middle; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_div,abs_of_pos hq]
    have ha := mul_le_mul hr (unit_diff hv) (abs_nonneg _) (by positivity : 0 ≤ 2*d)
    have hb := div_le_div_of_nonneg_right hH hq.le
    have hT : 1 ≤ d/q := (le_div_iff₀ hq).2 (by simpa using hqd)
    have hc := mul_le_mul_of_nonneg_left hT (show 0 ≤ 2*d by positivity)
    calc
      _ ≤ 2*d+6*d^2/q := by linarith only [ha,hb]
      _ ≤ 8*d*(d/q) := by rw [show 6*d^2/q = 6*d*(d/q) by ring]; linarith only [hc]

private theorem mixed_at_base {g : ℝ} {x y : Axis}
    (hS : 0 < S g x y) :
    mixed (zZero g x y) x.A y.A = H g x y ∧
      mixed (zZero g x y) (x.B g) (y.B g) = 0 := by
  constructor
  · unfold mixed zZero H
    field_simp [hS.ne']
    unfold S
    ring
  · unfold mixed zZero
    field_simp [hS.ne']
    unfold S
    ring

/-- Both independent projection windows are forced at each neighboring angle. -/
theorem signedPrefixActive_windows {g d : ℝ} (hg : 0 < g) (hg' : g ≤ 1/4)
    {x y : Axis} (hx : x.Admissible g) (hy : y.Admissible g)
    {K : Set ℝ} (ha : SignedPrefixActive g d x y K) {z : ℝ}
    (hz : |z-zZero g x y| ≤ d) :
    |mixed z x.A y.A| ≤ 20*d ∧ |mixed z (x.B g) (y.B g)| ≤ 8*d := by
  have hS := (parameter_bounds hg hg' hx hy).1.1
  have ⟨hA,hB⟩ := mixed_at_base (show 0 < S g x y by linarith only [hS])
  have step (u v : ℝ) (hu : u ∈ Icc 2 4) (hv : v ∈ Icc 2 4) :
      |mixed z u v-mixed (zZero g x y) u v| ≤ 8*d := by
    rw [show mixed z u v-mixed (zZero g x y) u v = -((z-zZero g x y)*(u+v)) by unfold mixed; ring,
      abs_neg,abs_mul,abs_of_nonneg (by linarith only [hu.1,hv.1] : 0 ≤ u+v)]
    exact (mul_le_mul hz (by linarith only [hu.2,hv.2]) (by linarith only [hu.1,hv.1])
      ((abs_nonneg _).trans hz)).trans_eq (mul_comm _ _)
  have hA' := step x.A y.A (Axis.A_bounds hx) (Axis.A_bounds hy)
  have hB' := step (x.B g) (y.B g) (Axis.B_bounds hg.le hx) (Axis.B_bounds hg.le hy)
  rw [hA] at hA'
  rw [hB,sub_zero] at hB'
  have ht := abs_sub_le (mixed z x.A y.A) (H g x y) 0
  simp only [sub_zero] at ht
  exact ⟨by linarith only [ht,ha.1,hA'],hB'⟩

end Favard.TripleGeometry
