import Favard.KernelDigits
import Favard.CopyEnergy
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Real.OfDigits
import Mathlib.MeasureTheory.Integral.Prod

/-! Coordinates for a normalized ordered triple in a four-corner parent.
The second axis is already reflected. Measure coordinates are ordered as
(angle, position) on the input and (first residual, third residual) on the output. -/

noncomputable section
open MeasureTheory Set
namespace Favard.TripleGeometry

/-- The common middle prefix, the two close suffixes and the outer suffix. -/
structure Axis where
  P : ℝ
  U : ℝ
  V : ℝ
  W : ℝ

namespace Axis
def first (a : Axis) (g : ℝ) := (a.P + g * a.U) / 4
def second (a : Axis) (g : ℝ) := (a.P + g * (3 + a.V)) / 4
def third (a : Axis) := (3 + a.W) / 4
def A (a : Axis) := 3 + a.V - a.U
def B (a : Axis) (g : ℝ) := 3 + a.W - a.P - g * a.U

/-- A prefix of length k-1 lies below 1-4g, where g=4^(-k). -/
def Admissible (a : Axis) (g : ℝ) : Prop :=
  a.P ∈ Icc 0 (1-4*g) ∧ a.U ∈ Icc 0 1 ∧ a.V ∈ Icc 0 1 ∧ a.W ∈ Icc 0 1

theorem A_bounds {a : Axis} {g : ℝ} (ha : a.Admissible g) : a.A ∈ Icc 2 4 := by
  obtain ⟨_, ⟨hU,hU'⟩, ⟨hV,hV'⟩, _⟩ := ha
  constructor <;> unfold A <;> linarith

theorem B_bounds {a : Axis} {g : ℝ} (hg : 0 ≤ g) (ha : a.Admissible g) :
    a.B g ∈ Icc 2 4 := by
  obtain ⟨⟨hP,hP'⟩, ⟨hU,hU'⟩, _, ⟨hW,hW'⟩⟩ := ha
  constructor <;> unfold B <;> nlinarith [mul_nonneg hg hU, mul_le_of_le_one_right hg hU']

end Axis

def S (g : ℝ) (x y : Axis) := x.B g + y.B g
def zZero (g : ℝ) (x y : Axis) := x.B g / S g x y
def H (g : ℝ) (x y : Axis) := (x.A * y.B g - y.A * x.B g) / S g x y
def r (g : ℝ) (x y : Axis) := (x.A + y.A) / S g x y

/-- The y endpoint in the original orientation is L minus its reflected endpoint.
For words of interval width δ in a unit parent, L=1-δ. -/
def project (L z X Y : ℝ) := (1-z)*X + z*(L-Y)

theorem projected_differences (g L z : ℝ) (x y : Axis) :
    project L z x.third y.third - project L z (x.first g) (y.first g) =
      (x.B g - S g x y*z)/4 ∧
    project L z (x.second g) (y.second g) - project L z (x.first g) (y.first g) =
      g*(x.A-(x.A+y.A)*z)/4 := by
  unfold project Axis.first Axis.second Axis.third S Axis.B Axis.A
  constructor <;> ring

theorem parameter_bounds {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1/4) {x y : Axis}
    (hx : x.Admissible g) (hy : y.Admissible g) :
    S g x y ∈ Icc 4 8 ∧ zZero g x y ∈ Icc (1/3) (2/3) ∧
    r g x y ∈ Icc (1/2) 2 ∧ g * r g x y ∈ Ioc 0 (1/2) := by
  obtain ⟨hx₁,hx₂⟩ := Axis.B_bounds hg.le hx
  obtain ⟨hy₁,hy₂⟩ := Axis.B_bounds hg.le hy
  obtain ⟨hx₃,hx₄⟩ := Axis.A_bounds hx
  obtain ⟨hy₃,hy₄⟩ := Axis.A_bounds hy
  have hs : 0 < S g x y := by unfold S; linarith
  have hr : r g x y ∈ Icc (1/2) 2 := by
    constructor
    · apply (le_div_iff₀ hs).2
      unfold S
      linarith
    · apply (div_le_iff₀ hs).2
      unfold S
      linarith
  refine ⟨⟨by unfold S; linarith, by unfold S; linarith⟩,
    ⟨(le_div_iff₀ hs).2 ?_, (div_le_iff₀ hs).2 ?_⟩, hr, ?_, ?_⟩
  · unfold S; linarith
  · unfold S; linarith
  · exact mul_pos hg (lt_of_lt_of_le (by norm_num) hr.1)
  · nlinarith [mul_nonneg hg.le (sub_nonneg.mpr hr.2)]

theorem scale_bounds (k : ℕ) : 0 < kernelScale (k+1) ∧ kernelScale (k+1) ≤ 1/4 := by
  refine ⟨kernelScale_pos _, ?_⟩
  rw [kernelScale_succ]
  have h : (1/4 : ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  change ((1/4 : ℝ)^k)/4 ≤ 1/4
  linarith

def width (g q : ℝ) := g*q/4
def angleScale (g q : ℝ) (x y : Axis) := g*q / S g x y
def angle (g q : ℝ) (x y : Axis) (v : ℝ × ℝ) :=
  zZero g x y + angleScale g q x y * (v.2-v.1)
def middle (g q : ℝ) (x y : Axis) (v : ℝ × ℝ) :=
  (1-g*r g x y)*v.1 + g*r g x y*v.2 - H g x y/q
def residual (δ pos start : ℝ) := (pos-start)/δ

/-- Equation (3) for all positions and angles, including projected interval endpoints. -/
theorem residual_coordinates {g q : ℝ} (hg : 0 < g) (hq : 0 < q) (L z pos : ℝ)
    (x y : Axis) (hs : 0 < S g x y) :
    let v₁ := residual (width g q) pos (project L z (x.first g) (y.first g))
    let v₂ := residual (width g q) pos (project L z (x.second g) (y.second g))
    let v₃ := residual (width g q) pos (project L z x.third y.third)
    angle g q x y (v₁,v₃) = z ∧ middle g q x y (v₁,v₃) = v₂ := by
  obtain ⟨ho,hi⟩ := projected_differences g L z x y
  generalize project L z (x.first g) (y.first g) = a at *
  generalize project L z (x.second g) (y.second g) = b at *
  generalize project L z x.third y.third = c at *
  have hc : c = a+(x.B g-S g x y*z)/4 := by linarith
  have hb : b = a+g*(x.A-(x.A+y.A)*z)/4 := by linarith
  rw [hb,hc]
  constructor
  · dsimp [angle, angleScale, zZero, residual, width]
    field_simp [hg.ne', hq.ne', hs.ne']
    ring
  · dsimp [middle, residual, width, r, H]
    field_simp [hg.ne', hq.ne', hs.ne']
    unfold S
    ring

private def plane : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

/-- One triangular chart with arbitrary measurable translations in its second coordinate. -/
private theorem map_fiber {b : ℝ → ℝ} (hb : Measurable b) {c : ℝ} (hc : 0 < c) :
    Measure.map (fun p : ℝ × ℝ => (p.1, (p.2-b p.1)/c)) plane = ENNReal.ofReal c • plane := by
  have h (a : ℝ) : Measure.map (fun t : ℝ => (t-a)/c) volume =
      ENNReal.ofReal c • (volume : Measure ℝ) := by
    have hx := Measure.map_addHaar_smul (volume : Measure ℝ) (inv_ne_zero hc.ne')
    have ht := (measurePreserving_add_right (volume : Measure ℝ) (-a)).map_eq
    have he : (fun t : ℝ => (t-a)/c) = (fun t : ℝ => c⁻¹ • t) ∘ (fun t => t + -a) := by
      funext t
      simp [div_eq_inv_mul, sub_eq_add_neg]
    rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), ht, hx]
    simp [Module.finrank_self, abs_of_pos hc]
  have hm : Measurable (Function.uncurry (fun a t : ℝ => (t-b a)/c)) :=
    (measurable_snd.sub (hb.comp measurable_fst)).div_const c
  have hz := (MeasurePreserving.id (volume : Measure ℝ)).skew_product hm
    (Filter.Eventually.of_forall (fun a => h (b a)))
  simpa [plane, Measure.prod_smul_right] using hz.map_eq

private theorem fiber_integral {b : ℝ → ℝ} (hb : Measurable b) {c : ℝ} (hc : 0 < c)
    (F : ℝ × ℝ → ℝ) (hF : Measurable F) :
    (∫ p, F (p.1, (p.2-b p.1)/c) ∂plane) = c * ∫ v, F v ∂plane := by
  have hm : Measurable (fun p : ℝ × ℝ => (p.1, (p.2-b p.1)/c)) := by fun_prop
  rw [← integral_map_of_stronglyMeasurable hm hF.stronglyMeasurable, map_fiber hb hc,
    integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul]

set_option maxHeartbeats 1000000 in
/-- Product Lebesgue substitution, valid for signed Borel tests. -/
theorem residual_integral {δ scale : ℝ} (hδ : 0 < δ) (hscale : 0 < scale)
    (z₀ : ℝ) (a : ℝ → ℝ) (ha : Measurable a) (F : ℝ × ℝ → ℝ) (hF : Measurable F) :
    (∫ p : ℝ × ℝ, let u := (p.2-a p.1)/δ; F (u, u+(p.1-z₀)/scale)) =
    (δ*scale) * ∫ v : ℝ × ℝ, F v := by
  let G (p : ℝ × ℝ) := F (p.1, (p.2-(z₀-scale*p.1))/scale)
  have hG : Measurable G := by dsimp [G]; fun_prop
  have he (p : ℝ × ℝ) (u : ℝ) : u+(p.1-z₀)/scale = (p.1-(z₀-scale*u))/scale := by
    field_simp
    ring
  change (∫ p, _ ∂plane) = _ * ∫ v, F v ∂plane
  trans ∫ p, (G ∘ Prod.swap) (p.1, (p.2-a p.1)/δ) ∂plane
  · apply integral_congr_ae
    filter_upwards with p
    exact congrArg (fun t => F ((p.2-a p.1)/δ,t)) (he p _)
  rw [fiber_integral ha hδ _ (hG.comp measurable_swap)]
  have hs : (∫ p, (G ∘ Prod.swap) p ∂plane) = ∫ p, G p ∂plane := integral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) G
  rw [hs, show (∫ p, G p ∂plane) = scale * ∫ p, F p ∂plane from
    fiber_integral (b := fun u => z₀-scale*u) (by fun_prop) hscale F hF]
  ring

/-- Actual residuals of the two extreme projected words. -/
def extreme (g q L : ℝ) (x y : Axis) (p : ℝ × ℝ) : ℝ × ℝ :=
  (residual (width g q) p.2 (project L p.1 (x.first g) (y.first g)),
   residual (width g q) p.2 (project L p.1 x.third y.third))

/-- Inverse chart, on the entire plane. -/
def physical (g q L : ℝ) (x y : Axis) (v : ℝ × ℝ) : ℝ × ℝ :=
  let z := angle g q x y v
  (z, project L z (x.first g) (y.first g) + width g q * v.1)

theorem inverse_chart {g q : ℝ} (hg : 0 < g) (hq : 0 < q) (L : ℝ) (x y : Axis)
    (hs : 0 < S g x y) :
    Function.LeftInverse (physical g q L x y) (extreme g q L x y) ∧
    Function.RightInverse (physical g q L x y) (extreme g q L x y) := by
  have hd : width g q ≠ 0 := by unfold width; positivity
  constructor
  · intro p
    have hz := (residual_coordinates hg hq L p.1 p.2 x y hs).1
    change angle g q x y (extreme g q L x y p) = p.1 at hz
    apply Prod.ext
    · exact hz
    · change project L (angle g q x y (extreme g q L x y p)) _ _ +
          width g q * (extreme g q L x y p).1 = p.2
      rw [hz]
      simp [extreme, residual, mul_div_cancel₀, hd]
  · intro v
    have ho := (projected_differences g L (angle g q x y v) x y).1
    apply Prod.ext
    · simp [extreme, physical, residual, hd]
    · change (_+width g q*v.1-project L _ x.third y.third)/width g q = v.2
      apply (div_eq_iff hd).2
      dsimp only [physical]
      rw [show project L (angle g q x y v) x.third y.third =
        project L (angle g q x y v) (x.first g) (y.first g) +
        (x.B g-S g x y*angle g q x y v)/4 by linarith]
      simp only [angle, angleScale, zZero, width]
      field_simp [hs.ne']
      ring

/-- Formulas (3)–(4) for a Borel test of the angle and all three residuals.
The support condition puts the transformed integral on the closed unit square.
Angular cutoffs or signed tests can be included in F. -/
theorem triple_test_integral {g q : ℝ} (hg : 0 < g) (hq : 0 < q) (L : ℝ)
    (x y : Axis) (hs : 0 < S g x y) (F : ℝ × ℝ × ℝ × ℝ → ℝ) (hF : Measurable F)
    (hSupp : ∀ z a b c, (a,c) ∉ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) → F (z,a,b,c) = 0) :
    (∫ p : ℝ × ℝ, F (p.1, (extreme g q L x y p).1,
       residual (width g q) p.2 (project L p.1 (x.second g) (y.second g)),
       (extreme g q L x y p).2)) =
      (width g q * angleScale g q x y) *
      ∫ v in (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1),
        F (angle g q x y v, v.1, middle g q x y v, v.2) := by
  let test (v : ℝ × ℝ) := F (angle g q x y v, v.1, middle g q x y v, v.2)
  have hm : Measurable test := by dsimp [test, angle, middle]; fun_prop
  have hd : 0 < width g q := by unfold width; positivity
  have hl : 0 < angleScale g q x y := by unfold angleScale; positivity
  have hc (p : ℝ × ℝ) :
      angle g q x y (extreme g q L x y p) = p.1 ∧
      middle g q x y (extreme g q L x y p) =
      residual (width g q) p.2 (project L p.1 (x.second g) (y.second g)) :=
    residual_coordinates hg hq L p.1 p.2 x y hs
  have hv (p : ℝ × ℝ) : (extreme g q L x y p).2 = (extreme g q L x y p).1 +
      (p.1-zZero g x y)/angleScale g q x y := by
    have h := (hc p).1
    unfold angle at h
    field_simp [hl.ne']
    linarith
  calc
    _ = ∫ p : ℝ × ℝ, test (extreme g q L x y p) := by
      apply integral_congr_ae
      filter_upwards with p
      simp [test, (hc p).1, (hc p).2]
    _ = (width g q * angleScale g q x y) * ∫ v, test v := by
      have he (p : ℝ × ℝ) : extreme g q L x y p =
          ((extreme g q L x y p).1, (extreme g q L x y p).1 +
          (p.1-zZero g x y)/angleScale g q x y) := Prod.ext rfl (hv p)
      exact (integral_congr_ae (Filter.Eventually.of_forall
        (fun p => congrArg test (he p)))).trans
        (residual_integral hd hl (zZero g x y)
          (fun z => project L z (x.first g) (y.first g)) (by unfold project; fun_prop) test hm)
    _ = _ := by
      congr 1
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun v hv => hSupp _ _ _ _ hv)).symm

/-- The stated per-pattern count times the Jacobian, prior to averaging in the digits. -/
theorem count_times_jacobian (k s : ℕ) (x y : Axis) :
    (4:ℝ)^(3*(k+1+s)) * kernelScale k / 256 *
      (width (kernelScale k) (kernelScale s) * angleScale (kernelScale k) (kernelScale s) x y) =
    1/(16*kernelScale s*S (kernelScale k) x y) := by
  have h (n : ℕ) : kernelScale n = ((4:ℝ)^n)⁻¹ := by simp [kernelScale, one_div]
  rw [Nat.mul_comm 3, pow_mul, pow_add, pow_add, pow_one]
  unfold width angleScale
  rw [h k, h s] at *
  field_simp
  ring

/-- Remaining tails, normalized back to unit size. -/
structure Tail where
  U : ℝ
  V : ℝ
  W : ℝ

def Tail.Unit (t : Tail) : Prop := t.U ∈ Icc 0 1 ∧ t.V ∈ Icc 0 1 ∧ t.W ∈ Icc 0 1

def Axis.append (a : Axis) (d : ℝ) (t : Tail) : Axis :=
  ⟨a.P, a.U + d*t.U, a.V + d*t.V, a.W + d*t.W⟩

theorem append_admissible {g d : ℝ} (hd : 0 ≤ d) (a : Axis) (t : Tail) (ht : t.Unit)
    (hP : a.P ∈ Icc 0 (1-4*g)) (hU : a.U ∈ Icc 0 (1-d))
    (hV : a.V ∈ Icc 0 (1-d)) (hW : a.W ∈ Icc 0 (1-d)) :
    (a.append d t).Admissible g := by
  have h {s v : ℝ} (hs : s ∈ Icc 0 (1-d)) (hv : v ∈ Icc 0 1) :
      s+d*v ∈ Icc 0 1 :=
    ⟨add_nonneg hs.1 (mul_nonneg hd hv.1), by linarith [hs.2, mul_le_of_le_one_right hd hv.2]⟩
  exact ⟨hP, h hU ht.1, h hV ht.2.1, h hW ht.2.2⟩

def Tail.dA (t : Tail) := t.V - t.U
def Tail.dB (t : Tail) (g : ℝ) := t.W - g*t.U
def mixed (z a b : ℝ) := (1-z)*a-z*b
def firstVariation (g : ℝ) (x y : Axis) (tx ty : Tail) :=
  mixed (zZero g x y) tx.V ty.V -
  (1-g*r g x y)*mixed (zZero g x y) tx.U ty.U -
  r g x y*mixed (zZero g x y) tx.W ty.W

private theorem tail_bounds {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1) {t : Tail}
    (ht : t.Unit) : |t.dA| ≤ 1 ∧ |t.dB g| ≤ 1 := by
  obtain ⟨⟨hu,hu'⟩,⟨hv,hv'⟩,⟨hw,hw'⟩⟩ := ht
  constructor <;> rw [abs_le] <;> constructor <;> simp only [Tail.dA, Tail.dB] <;>
    nlinarith [mul_nonneg hg hu, mul_le_of_le_one_right hg hu']

private theorem mixed_bound {z a b : ℝ} (hz : z ∈ Icc 0 1)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |mixed z a b| ≤ 1 := by
  calc
    _ ≤ |(1-z)*a|+|z*b| := by
      simpa [mixed] using abs_sub_le ((1-z)*a) 0 (z*b)
    _ = (1-z)*|a|+z*|b| := by rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hz.2),
      abs_of_nonneg hz.1]
    _ ≤ (1-z)*1+z*1 := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hz.2))
      (mul_le_mul_of_nonneg_left hb hz.1)
    _ = 1 := by ring

private theorem H_eq (g : ℝ) (x y : Axis) (hs : 0 < S g x y) :
    H g x y = x.A - zZero g x y * (x.A+y.A) := by
  unfold H zZero
  field_simp [hs.ne']
  unfold S
  ring

set_option maxHeartbeats 1000000 in
/-- A simultaneous freezing estimate with numerical constants, also at k=1.
Here d can be any nonnegative tail scale for which both endpoints are admissible. -/
theorem uniform_linearization {g d : ℝ} (hg : 0 < g) (hg' : g ≤ 1/4) (hd : 0 ≤ d)
    (x y : Axis) (tx ty : Tail) (hx : x.Admissible g) (hy : y.Admissible g)
    (htx : tx.Unit) (hty : ty.Unit)
    (hx' : (x.append d tx).Admissible g) (hy' : (y.append d ty).Admissible g) :
    let X := x.append d tx
    let Y := y.append d ty
    |H g X Y - H g x y - d * firstVariation g x y tx ty| ≤ 6*d^2 ∧
    |zZero g X Y - zZero g x y| ≤ d ∧ |r g X Y - r g x y| ≤ 2*d ∧
    |g*r g X Y - g*r g x y| ≤ 2*d ∧ |S g X Y - S g x y| ≤ 2*d := by
  let X := x.append d tx
  let Y := y.append d ty
  change |H g X Y - H g x y - d * firstVariation g x y tx ty| ≤ 6*d^2 ∧ _
  have ⟨hS,hz,hr,_⟩ := parameter_bounds hg hg' hx hy
  have ⟨hS',_,_,_⟩ := parameter_bounds hg hg' hx' hy'
  change S g X Y ∈ Icc 4 8 at hS'
  have hs : 0 < S g x y := lt_of_lt_of_le (by norm_num) hS.1
  have hs' : 0 < S g X Y := lt_of_lt_of_le (by norm_num) hS'.1
  have hAx : X.A = x.A+d*tx.dA := by dsimp [X, Axis.A, Axis.append, Tail.dA]; ring
  have hAy : Y.A = y.A+d*ty.dA := by dsimp [Y, Axis.A, Axis.append, Tail.dA]; ring
  have hBx : X.B g = x.B g+d*tx.dB g := by dsimp [X, Axis.B, Axis.append, Tail.dB]; ring
  have hBy : Y.B g = y.B g+d*ty.dB g := by dsimp [Y, Axis.B, Axis.append, Tail.dB]; ring
  have hsum : S g X Y = S g x y+d*(tx.dB g+ty.dB g) := by unfold S; rw [hBx,hBy]; ring
  have hz0 : zZero g x y*S g x y = x.B g := div_mul_cancel₀ _ hs.ne'
  have hz1 : zZero g X Y*S g X Y = X.B g := div_mul_cancel₀ _ hs'.ne'
  have hr0 : r g x y*S g x y = x.A+y.A := div_mul_cancel₀ _ hs.ne'
  have hr1 : r g X Y*S g X Y = X.A+Y.A := div_mul_cancel₀ _ hs'.ne'
  have z_id : (zZero g X Y-zZero g x y)*S g X Y =
      d*mixed (zZero g x y) (tx.dB g) (ty.dB g) := by
    rw [sub_mul,hz1,hBx,hsum,mul_add,hz0]
    unfold mixed
    ring
  let err := tx.dA + ty.dA - r g x y * (tx.dB g + ty.dB g)
  have r_id : (r g X Y-r g x y)*S g X Y = d*err := by
    rw [sub_mul,hr1,hAx,hAy,hsum,mul_add,hr0]
    dsimp [err]
    ring
  have hh : H g X Y-H g x y-d*firstVariation g x y tx ty =
      -(zZero g X Y-zZero g x y)*d*err := by
    have hv : firstVariation g x y tx ty = mixed (zZero g x y) tx.dA ty.dA -
        r g x y*mixed (zZero g x y) (tx.dB g) (ty.dB g) := by
      unfold firstVariation mixed Tail.dA Tail.dB
      ring
    rw [H_eq _ _ _ hs',H_eq _ _ _ hs,hAx,hAy,hv]
    dsimp [err]
    have hzid := z_id
    rw [hsum] at hzid
    unfold mixed at hzid ⊢
    linear_combination (zZero g X Y-zZero g x y)*hr0 - r g x y*hzid
  have ⟨hax,hbx⟩ := tail_bounds hg.le (by linarith) htx
  have ⟨hay,hby⟩ := tail_bounds hg.le (by linarith) hty
  have hab : |tx.dA+ty.dA| ≤ 2 := (abs_add_le _ _).trans (by linarith)
  have hbb : |tx.dB g+ty.dB g| ≤ 2 := (abs_add_le _ _).trans (by linarith)
  have hrr : |r g x y| ≤ 2 := by rw [abs_of_nonneg (by linarith [hr.1] : 0 ≤ r g x y)]; exact hr.2
  have herr : |err| ≤ 6 := by
    calc
      _ ≤ |tx.dA+ty.dA|+|r g x y*(tx.dB g+ty.dB g)| := by
        simpa [err] using abs_sub_le (tx.dA+ty.dA) 0 (r g x y*(tx.dB g+ty.dB g))
      _ ≤ 2+2*2 := by rw [abs_mul]; gcongr
      _ = 6 := by norm_num
  have hm := mixed_bound (z := zZero g x y) ⟨by linarith [hz.1], by linarith [hz.2]⟩ hbx hby
  have hzbound : |zZero g X Y-zZero g x y| ≤ d := by
    have h := congrArg abs z_id
    rw [abs_mul,abs_mul,abs_of_pos hs',abs_of_nonneg hd] at h
    nlinarith only [h, hd, mul_le_mul_of_nonneg_left hm hd, abs_nonneg (zZero g X Y-zZero g x y),
      mul_nonneg (abs_nonneg (zZero g X Y-zZero g x y)) (sub_nonneg.mpr hS'.1)]
  have hrbound : |r g X Y-r g x y| ≤ 2*d := by
    have h := congrArg abs r_id
    rw [abs_mul,abs_mul,abs_of_pos hs',abs_of_nonneg hd] at h
    nlinarith only [h, hd, mul_le_mul_of_nonneg_left herr hd, abs_nonneg (r g X Y-r g x y),
      mul_nonneg (abs_nonneg (r g X Y-r g x y)) (sub_nonneg.mpr hS'.1)]
  refine ⟨?_,hzbound,hrbound,?_,?_⟩
  · rw [hh,abs_mul,abs_mul,abs_neg,abs_of_nonneg hd]
    calc
      _ ≤ d*d*6 := mul_le_mul (mul_le_mul_of_nonneg_right hzbound hd) herr (abs_nonneg _) (by positivity)
      _ = 6*d^2 := by ring
  · rw [← mul_sub,abs_mul,abs_of_pos hg]
    calc
      _ ≤ 1*(2*d) := mul_le_mul (by linarith) hrbound (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  · rw [hsum,add_sub_cancel_left,abs_mul,abs_of_nonneg hd]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hbb hd

/-- Numerical bounds for all three coefficients in (5). -/
theorem variation_coefficients {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1/4) {x y : Axis}
    (hx : x.Admissible g) (hy : y.Admissible g) :
    |(1:ℝ)| ∈ Icc (1/2) 2 ∧ |-(1-g*r g x y)| ∈ Icc (1/2) 2 ∧
    |-r g x y| ∈ Icc (1/2) 2 := by
  obtain ⟨_,_,hr,ha⟩ := parameter_bounds hg hg' hx hy
  have h := ha.1
  have h' := ha.2
  rw [abs_neg,abs_neg,abs_of_nonneg (by linarith : 0 ≤ 1-g*r g x y),
    abs_of_nonneg (by linarith [hr.1] : 0 ≤ r g x y)]
  exact ⟨by norm_num, ⟨by linarith,by linarith⟩,hr⟩

/-- At the first differing 4-ary digit of two intersecting open word hulls,
the two labels are 1 and 2. The interval endpoints are allowed to coincide. -/
theorem positive_child_overlap {t pos : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ 1) (i j : Fin 4)
    (hne : i ≠ j) (hi : pos ∈ Ioo (prefixShift i t) (prefixShift i t+1))
    (hj : pos ∈ Ioo (prefixShift j t) (prefixShift j t+1)) :
    (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) := by
  have hd : 0 < 1+t := by linarith
  have hl : 1 ≤ normShift t := (le_div_iff₀ hd).2 (by linarith)
  have hu : normShift t ≤ 3/2 := (div_le_iff₀ hd).2 (by linarith)
  obtain ⟨hi₁,hi₂⟩ := hi
  obtain ⟨hj₁,hj₂⟩ := hj
  fin_cases i <;> fin_cases j <;> norm_num [prefixShift] at * <;> linarith

/-- Finite binary addresses, with each bit carrying the geometric digit 0 or 3. -/
abbrev Bit := Fin 2
def bitValue : List Bit → ℝ
  | [] => 0
  | b :: w => (3*(b.val : ℝ)+bitValue w)/4

theorem bitValue_bounds (w : List Bit) : bitValue w ∈ Icc 0 (1-kernelScale w.length) := by
  induction w with
  | nil => norm_num [bitValue,kernelScale]
  | cons b w ih =>
    have h := ih.1
    have h' := ih.2
    fin_cases b <;> simp only [List.length_cons,kernelScale_succ,bitValue] <;>
      norm_num <;> constructor <;> linarith

theorem bitValue_append (w v : List Bit) :
    bitValue (w++v) = bitValue w + kernelScale w.length * bitValue v := by
  induction w with
  | nil => simp [bitValue,kernelScale]
  | cons b w ih => simp only [List.cons_append,bitValue,List.length_cons,kernelScale_succ,ih]; ring

abbrev Bits (l : ℕ) := List.Vector Bit l

/-- Free coordinates of one normalized split pattern, with actual separation k=j+1. -/
abbrev AxisDigits (j s : ℕ) := Bits j × Bits s × Bits s × Bits (j+1+s)
abbrev Pattern (j s : ℕ) := AxisDigits j s × AxisDigits j s

def digitAxis {j s : ℕ} (w : AxisDigits j s) : Axis :=
  ⟨bitValue w.1.val, bitValue w.2.1.val, bitValue w.2.2.1.val, bitValue w.2.2.2.val⟩

theorem digitAxis_admissible {j s : ℕ} (w : AxisDigits j s) :
    (digitAxis w).Admissible (kernelScale (j+1)) := by
  have hu {n : ℕ} (l : Bits n) : bitValue l.val ∈ Icc 0 1 := by
    have h := bitValue_bounds l.val
    exact ⟨h.1, le_trans h.2 (sub_le_self _ (kernelScale_pos _).le)⟩
  have hp := bitValue_bounds w.1.val
  rw [w.1.property] at hp
  rw [kernelScale_succ]
  exact ⟨⟨hp.1,by dsimp [digitAxis]; linarith [hp.2]⟩,hu _,hu _,hu _⟩

/-- The three complete finite addresses, after removing the common prefix. -/
def splitWords {j s : ℕ} (w : AxisDigits j s) : List Bit × List Bit × List Bit :=
  (0 :: (w.1.val ++ (0 :: w.2.1.val)),
   0 :: (w.1.val ++ (1 :: w.2.2.1.val)),
   1 :: w.2.2.2.val)

theorem splitWords_coordinates {j s : ℕ} (w : AxisDigits j s) :
    bitValue (splitWords w).1 = (digitAxis w).first (kernelScale (j+1)) ∧
    bitValue (splitWords w).2.1 = (digitAxis w).second (kernelScale (j+1)) ∧
    bitValue (splitWords w).2.2 = (digitAxis w).third := by
  simp [splitWords,bitValue,bitValue_append,digitAxis,Axis.first,Axis.second,Axis.third,
    kernelScale_succ,w.1.property]
  constructor <;> ring

/-- Recovering P,U,V,W from the addresses proves no multiplicities are lost. -/
theorem splitWords_injective (j s : ℕ) : Function.Injective (@splitWords j s) := by
  rintro ⟨P,U,V,W⟩ ⟨P',U',V',W'⟩ heq
  obtain ⟨h1,h2,h3⟩ : (P.val ++ (0::U.val)) = P'.val ++ (0::U'.val) ∧
      (P.val ++ (1::V.val)) = P'.val ++ (1::V'.val) ∧ W.val = W'.val := by
    simpa [splitWords] using heq
  have hp := List.append_inj h1 (P.property.trans P'.property.symm)
  have hv := List.append_inj h2 (P.property.trans P'.property.symm)
  have eP : P=P' := Subtype.ext hp.1
  have eU : U=U' := Subtype.ext (List.cons.inj hp.2).2
  have eV : V=V' := Subtype.ext (List.cons.inj hv.2).2
  have eW : W=W' := Subtype.ext h3
  subst_vars
  rfl

/-- Cardinality of one fixed normalized two-axis pattern. -/
theorem pattern_count (j s : ℕ) :
    (Fintype.card (Pattern j s) : ℝ) =
    (4:ℝ)^(3*((j+1)+1+s)) * kernelScale (j+1) / 256 := by
  have hcard : Fintype.card (Pattern j s) = 2^(4*j+6*s+2) := by
    simp only [Pattern,AxisDigits,Bits,Bit,Fintype.card_prod,card_vector,Fintype.card_fin,
      ← pow_add]
    congr 1
    omega
  rw [hcard]
  push_cast
  rw [show kernelScale (j+1) = ((4:ℝ)^(j+1))⁻¹ by simp [kernelScale,one_div]]
  have h4 : (4:ℝ) = 2^2 := by norm_num
  rw [h4,← pow_mul,← pow_mul]
  field_simp
  rw [show (256:ℝ) = 2^8 by norm_num]
  simp only [← pow_add]
  congr 1
  omega

/-- Exact angular-spatial test in a unit parent at its physical width. -/
def patternTest {j s : ℕ} (w : Pattern j s) (F : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  let g := kernelScale (j+1)
  let q := kernelScale s
  let X := digitAxis w.1
  let Y := digitAxis w.2
  let L := 1-width g q
  F (p.1, (extreme g q L X Y p).1, residual (width g q) p.2
    (project L p.1 (X.second g) (Y.second g)), (extreme g q L X Y p).2)

def residualTest {j s : ℕ} (w : Pattern j s) (F : ℝ × ℝ × ℝ × ℝ → ℝ) (v : ℝ × ℝ) : ℝ :=
  let g := kernelScale (j+1)
  let q := kernelScale s
  let X := digitAxis w.1
  let Y := digitAxis w.2
  F (angle g q X Y v, v.1, middle g q X Y v, v.2)

/-- Equation (4) for the uniformly averaged actual binary suffixes of a fixed pattern.
The function may depend on the addresses and may be signed. -/
theorem fixed_pattern_average (j s : ℕ) (F : Pattern j s → ℝ × ℝ × ℝ × ℝ → ℝ)
    (hF : ∀ w, Measurable (F w)) (hSupp : ∀ w z a b c,
      (a,c) ∉ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) → F w (z,a,b,c) = 0) :
    (∑ w : Pattern j s, ∫ p : ℝ × ℝ, patternTest w (F w) p) =
    1/(16*kernelScale s) *
      ((Fintype.card (Pattern j s) : ℝ)⁻¹ * ∑ w : Pattern j s,
        (S (kernelScale (j+1)) (digitAxis w.1) (digitAxis w.2))⁻¹ *
          ∫ v in (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1), residualTest w (F w) v) := by
  let g := kernelScale (j+1)
  let q := kernelScale s
  have hcard : (0 : ℝ) < Fintype.card (Pattern j s) := by
    rw [pattern_count]
    positivity [kernelScale_pos (j+1)]
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  let X := digitAxis w.1
  let Y := digitAxis w.2
  have hs : 0 < S g X Y := by
    obtain ⟨hx,_⟩ := (parameter_bounds (scale_bounds j).1 (scale_bounds j).2
      (digitAxis_admissible w.1) (digitAxis_admissible w.2)).1
    exact lt_of_lt_of_le (by norm_num) hx
  have hh := triple_test_integral (g := g) (q := q) (kernelScale_pos _) (kernelScale_pos _)
    (1-width g q) X Y hs (F w) (hF w) (hSupp w)
  change (∫ p : ℝ × ℝ, patternTest w (F w) p) =
    (width g q*angleScale g q X Y) *
    (∫ v in (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1), residualTest w (F w) v) at hh
  rw [hh]
  have hc : (Fintype.card (Pattern j s) : ℝ) * (width g q*angleScale g q X Y) =
      1/(16*q*S g X Y) := (pattern_count j s) ▸ count_times_jacobian (j+1) s X Y
  have he := (eq_div_iff hcard.ne').2 (show
    (width g q*angleScale g q X Y) * (Fintype.card (Pattern j s) : ℝ) =
      1/(16*q*S g X Y) by simpa [mul_comm] using hc)
  rw [he]
  change _ = 1/(16*q)*(_*((S g X Y)⁻¹*_))
  ring

/-- Recursive first-difference classifier in the project's original base-four numbering. -/
def middleSplit : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => False
  | n+1, i, j =>
    let a := i / 4^n
    let b := j / 4^n
    if a = b then middleSplit n (i % 4^n) (j % 4^n)
    else (a=1 ∧ b=2) ∨ (a=2 ∧ b=1)

private theorem native_bounds (n i : ℕ) {t : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ 1) :
    prefixStart n i t ∈ Icc 0 (1-kernelScale n) := by
  have hd : 0 < 1+t := by linarith
  have hl : 1 ≤ normShift t := (le_div_iff₀ hd).2 (by linarith)
  have hu : normShift t ≤ 3/2 := (div_le_iff₀ hd).2 (by linarith)
  have hb (b : ℕ) : prefixShift b t ∈ Icc 0 3 := by
    unfold prefixShift
    split_ifs <;> constructor <;> linarith
  induction n generalizing i with
  | zero => norm_num [prefixStart,kernelScale]
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih (i%4^n)
    obtain ⟨h₃,h₄⟩ := hb (i/4^n)
    rw [prefixStart,kernelScale_succ]
    constructor <;> linarith

/-- The first differing symbols of every pair of original depth-n words whose open
projected intervals meet are the two opposite middle corners, also at both band edges. -/
theorem native_first_split (n i j : ℕ) (hi : i < 4^n) (hj : j < 4^n) (hne : i ≠ j)
    {t pos : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ 1)
    (hpi : pos ∈ Ioo (prefixStart n i t) (prefixStart n i t+kernelScale n))
    (hpj : pos ∈ Ioo (prefixStart n j t) (prefixStart n j t+kernelScale n)) :
    middleSplit n i j := by
  induction n generalizing i j pos with
  | zero => norm_num at hi hj; omega
  | succ n ih =>
    have hM : 0 < 4^n := by positivity
    have hdi : i / 4^n < 4 := (Nat.div_lt_iff_lt_mul hM).2 (by simpa [pow_succ,Nat.mul_comm] using hi)
    have hdj : j / 4^n < 4 := (Nat.div_lt_iff_lt_mul hM).2 (by simpa [pow_succ,Nat.mul_comm] using hj)
    obtain ⟨h₁,h₂⟩ := hpi
    obtain ⟨h₃,h₄⟩ := hpj
    simp only [prefixStart,kernelScale_succ] at h₁ h₂ h₃ h₄
    rw [middleSplit]
    by_cases h : i / 4^n = j / 4^n
    · simp only [h,ite_true]
      have hn : i%4^n ≠ j%4^n := by
        intro he
        apply hne
        calc
          i = i%4^n+4^n*(i/4^n) := (Nat.mod_add_div _ _).symm
          _ = j%4^n+4^n*(j/4^n) := by rw [he,h]
          _ = j := Nat.mod_add_div _ _
      apply ih _ _ (Nat.mod_lt _ hM) (Nat.mod_lt _ hM) hn (pos := 4*pos-prefixShift (j/4^n) t)
      · rw [h] at h₁ h₂
        constructor <;> linarith
      · constructor <;> linarith
    · simp only [h,ite_false]
      have ⟨hb₁,hb₂⟩ := native_bounds n (i % 4^n) ht ht'
      have ⟨hb₃,hb₄⟩ := native_bounds n (j % 4^n) ht ht'
      let a : Fin 4 := ⟨_,hdi⟩
      let b : Fin 4 := ⟨_,hdj⟩
      have hfin : a ≠ b := fun he => h (congrArg Fin.val he)
      have ha : 4*pos ∈ Ioo (prefixShift a.val t) (prefixShift a.val t+1) := by
        dsimp [a]; constructor <;> linarith
      have hb : 4*pos ∈ Ioo (prefixShift b.val t) (prefixShift b.val t+1) := by
        dsimp [b]; constructor <;> linarith
      rcases positive_child_overlap ht ht' a b hfin ha hb with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
      · exact Or.inl ⟨congrArg Fin.val e₁,congrArg Fin.val e₂⟩
      · exact Or.inr ⟨congrArg Fin.val e₁,congrArg Fin.val e₂⟩

theorem no_three_way_split {t pos : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ 1) (i j k : Fin 4)
    (hne : i ≠ j) (hi : pos ∈ Ioo (prefixShift i t) (prefixShift i t+1))
    (hj : pos ∈ Ioo (prefixShift j t) (prefixShift j t+1))
    (hk : pos ∈ Ioo (prefixShift k t) (prefixShift k t+1)) : k=i ∨ k=j := by
  by_contra! h
  have ha := positive_child_overlap ht ht' i j hne hi hj
  have hb := positive_child_overlap ht ht' k i h.1 hk hi
  rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases hb with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp_all

/-- Frozen coordinates and their normalized continuations from real finite strings. -/
def frozen {j s : ℕ} (m : ℕ) (w : AxisDigits j s) : Axis :=
  ⟨bitValue w.1.val, bitValue (w.2.1.val.take m), bitValue (w.2.2.1.val.take m),
    bitValue (w.2.2.2.val.take m)⟩

def continuation {j s : ℕ} (m : ℕ) (w : AxisDigits j s) : Tail :=
  ⟨bitValue (w.2.1.val.drop m),bitValue (w.2.2.1.val.drop m),bitValue (w.2.2.2.val.drop m)⟩

theorem finite_freezing {j s m : ℕ} (hm : m ≤ s) (w : AxisDigits j s) :
    (frozen m w).Admissible (kernelScale (j+1)) ∧ (continuation m w).Unit ∧
    (frozen m w).append (kernelScale m) (continuation m w) = digitAxis w := by
  have h {n : ℕ} (v : Bits n) (h : m ≤ n) : bitValue v.val =
      bitValue (v.val.take m)+kernelScale m*bitValue (v.val.drop m) := by
    have he := bitValue_append (v.val.take m) (v.val.drop m)
    simpa [v.property,Nat.min_eq_left h] using he
  have hu (l : List Bit) : bitValue l ∈ Icc 0 1 := by
    have hb := bitValue_bounds l
    exact ⟨hb.1, hb.2.trans (sub_le_self _ (kernelScale_pos _).le)⟩
  exact ⟨⟨(digitAxis_admissible w).1,hu _,hu _,hu _⟩,⟨hu _,hu _,hu _⟩,by
    obtain ⟨P,U,V,W⟩ := w
    simp only [frozen,continuation,digitAxis,Axis.append,Axis.mk.injEq]
    exact ⟨trivial,(h U hm).symm,(h V hm).symm,(h W (by omega)).symm⟩⟩

def ratio (g : ℝ) (x : Axis) := x.A / x.B g

theorem ratio_geometry {g : ℝ} (hg : 0 ≤ g) {x y : Axis}
    (hx : x.Admissible g) (hy : y.Admissible g) :
    ratio g x ∈ Icc (1/2) 2 ∧
    H g x y = (x.B g*y.B g/S g x y)*(ratio g x-ratio g y) := by
  obtain ⟨h₁,h₂⟩ := Axis.A_bounds hx
  obtain ⟨h₃,h₄⟩ := Axis.B_bounds hg hx
  obtain ⟨h₅,_⟩ := Axis.B_bounds hg hy
  have hbx : 0 < x.B g := by linarith
  have hby : 0 < y.B g := by linarith
  have hs : 0 < S g x y := by unfold S; linarith
  refine ⟨⟨(le_div_iff₀ hbx).2 (by linarith),(div_le_iff₀ hbx).2 (by linarith)⟩,?_⟩
  unfold H ratio
  field_simp [hbx.ne',hby.ne',hs.ne']

theorem collision_height {g q : ℝ} (hg : 0 < g) (hg' : g ≤ 1/4) (hq : 0 < q) {x y : Axis}
    (hx : x.Admissible g) (hy : y.Admissible g) {v : ℝ × ℝ}
    (hv : v ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) (hm : middle g q x y v ∈ Icc 0 1) :
    |H g x y| ≤ q := by
  have ha := (parameter_bounds hg hg' hx hy).2.2.2
  have h' : 0 ≤ 1-g*r g x y := by linarith [ha.2]
  have h0 : 0 ≤ (1-g*r g x y)*v.1+g*r g x y*v.2 := by
    exact add_nonneg (mul_nonneg h' hv.1.1) (mul_nonneg ha.1.le hv.2.1)
  have h1 : (1-g*r g x y)*v.1+g*r g x y*v.2 ≤ 1 := by
    linarith [mul_le_of_le_one_right h' hv.1.2,mul_le_of_le_one_right ha.1.le hv.2.2]
  obtain ⟨hm1,hm2⟩ := hm
  unfold middle at hm1 hm2
  have hL : -1 ≤ H g x y/q := by linarith
  have hU : H g x y/q ≤ 1 := by linarith
  rw [abs_le]
  constructor <;> linarith [(le_div_iff₀ hq).1 hL,(div_le_iff₀ hq).1 hU]

/-- Linearization (5) for the finite suffix lengths s-m,s-m,j+1+s-m, including m=s. -/
theorem finite_linearization {j s m : ℕ} (hm : m ≤ s) (w : Pattern j s) :
    let g := kernelScale (j+1)
    let d := kernelScale m
    let x := frozen m w.1
    let y := frozen m w.2
    |H g (digitAxis w.1) (digitAxis w.2)-H g x y-
      d*firstVariation g x y (continuation m w.1) (continuation m w.2)| ≤ 6*d^2 ∧
    |zZero g (digitAxis w.1) (digitAxis w.2)-zZero g x y| ≤ d ∧
    |r g (digitAxis w.1) (digitAxis w.2)-r g x y| ≤ 2*d ∧
    |g*r g (digitAxis w.1) (digitAxis w.2)-g*r g x y| ≤ 2*d ∧
    |S g (digitAxis w.1) (digitAxis w.2)-S g x y| ≤ 2*d := by
  obtain ⟨hx,htx,ex⟩ := finite_freezing hm w.1
  obtain ⟨hy,hty,ey⟩ := finite_freezing hm w.2
  simpa only [ex,ey] using uniform_linearization (scale_bounds j).1 (scale_bounds j).2
    (kernelScale_pos m).le _ _ _ _ hx hy htx hty
    (ex.symm ▸ digitAxis_admissible w.1) (ey.symm ▸ digitAxis_admissible w.2)

/-- Complement each binary digit in a finite word. -/
def complementBit (b : Bit) : Bit := if b=0 then 1 else 0

theorem bitValue_reflection (w : List Bit) :
    bitValue (w.map complementBit) = 1-kernelScale w.length-bitValue w := by
  induction w with
  | nil => norm_num [bitValue,kernelScale]
  | cons b w ih =>
    simp only [List.map_cons,List.length_cons,bitValue,kernelScale_succ,ih]
    fin_cases b <;> norm_num [complementBit] <;> ring

/-- Simultaneous reflection sends the spatial residual to its exact complement. -/
theorem residual_reflection {δ : ℝ} (hd : δ ≠ 0) (z pos X Y : ℝ) :
    residual δ (1-pos) (project (1-δ) z (1-δ-X) (1-δ-Y)) =
      1-residual δ pos (project (1-δ) z X Y) := by
  unfold residual project
  field_simp
  ring

/-- Removing h common digits from every word costs exactly the reciprocal of
the number of common 4-ary prefixes, for any measurable angular translations. -/
theorem common_prefix_cancellation (h : ℕ) (b : Fin (4^h) → ℝ → ℝ)
    (hb : ∀ i, Measurable (b i)) (F : ℝ × ℝ → ℝ) (hF : Measurable F) :
    (∑ i : Fin (4^h), ∫ p : ℝ × ℝ, F (p.1,(p.2-b i p.1)/kernelScale h)) =
    ∫ p : ℝ × ℝ, F p := by
  have hh (i : Fin (4^h)) :
      (∫ p : ℝ × ℝ, F (p.1,(p.2-b i p.1)/kernelScale h)) =
      kernelScale h * ∫ p : ℝ × ℝ, F p := fiber_integral (hb i) (kernelScale_pos h) F hF
  simp_rw [hh]
  simp [kernelScale,one_div]

/-- Standard base-four coding of an infinite string with geometric digits 0 and 3. -/
def streamDigit (b : Bit) : Fin 4 := ⟨3*b.val,by have := b.isLt; omega⟩
def streamValue (w : ℕ → Bit) := Real.ofDigits (fun i => streamDigit (w i))

def streamPrefix : ℕ → (ℕ → Bit) → List Bit
  | 0, _ => []
  | n+1, w => w 0 :: streamPrefix n (fun i => w (i+1))

theorem streamPrefix_length (m : ℕ) (w : ℕ → Bit) : (streamPrefix m w).length = m := by
  induction m generalizing w <;> simp [streamPrefix, *]

theorem streamValue_unit (w : ℕ → Bit) : streamValue w ∈ Icc 0 1 :=
  ⟨Real.ofDigits_nonneg _,Real.ofDigits_le_one _⟩

private theorem streamValue_succ (w : ℕ → Bit) :
    streamValue w = (3*(w 0).val+streamValue (fun i => w (i+1)))/4 := by
  have hh := Real.ofDigits_eq_sum_add_ofDigits (fun i => streamDigit (w i)) 1
  unfold streamValue
  convert! hh using 1
  norm_num [Real.ofDigitsTerm,streamDigit]
  ring

theorem stream_freezing (m : ℕ) (w : ℕ → Bit) :
    streamValue w = bitValue (streamPrefix m w)+kernelScale m*streamValue (fun i => w (i+m)) := by
  induction m generalizing w with
  | zero => simp [streamPrefix,bitValue,kernelScale]
  | succ m ih =>
    rw [streamValue_succ w,ih (fun i => w (i+1))]
    simp only [streamPrefix,bitValue,kernelScale_succ,Nat.add_assoc]
    ring

end Favard.TripleGeometry
