import Favard.SignedChangeLocalCount

/-! Segment coordinates for an actual signed pulse. The angular substitution
is one-dimensional after fixing the coarse segment coordinate r. -/
noncomputable section
open MeasureTheory Set Filter
namespace Favard

/-- Unscaled position of a change, in a word whose start is a+ep and width s. -/
def changePosition (a e s c r p : ℝ) : ℝ := a+e*p+s*(c+p*r)

def changeDenom (e E s z r R : ℝ) : ℝ := 4-e-E-s*r-z*R

def changeChartSlope (a A e E s z c C r R : ℝ) : ℝ :=
  (a+A+s*c+z*C)/changeDenom e E s z r R

theorem prefixCoeff_two_thirds (k i : ℕ) : |prefixCoeff k i| ≤ 2/3 := by
  induction k generalizing i with
  | zero => norm_num [prefixCoeff]
  | succ k ih =>
    have H := abs_le.mp (ih (i % 4^k))
    change |(prefixCoeff k (i%4^k)+(if i/4^k=1 then 2 else if i/4^k=2 then -2 else 0))/4| ≤ 2/3
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem changeDenom_lower {e E s z r R : ℝ} (he : |e| ≤ 2/3) (hE : |E| ≤ 2/3)
    (hs : s ∈ Icc 0 1) (hz : z ∈ Icc 0 1) (hr : |r| ≤ 1/2) (hR : |R| ≤ 1/2) :
    5/3 ≤ changeDenom e E s z r R := by
  have h (a b : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (hb : |b| ≤ 1/2) : a*b ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (abs_le.mp hb).2 ha.1).trans (by linarith only [ha.2])
  unfold changeDenom
  linarith only [(abs_le.mp he).2,(abs_le.mp hE).2,h s r hs hr,h z R hz hR]

theorem changeChartSlope_iff {a A e E s z c C r R p : ℝ} (hD : changeDenom e E s z r R ≠ 0) :
    changePosition a e s c r p + changePosition A E z C R p = 4*p ↔
      p = changeChartSlope a A e E s z c C r R := by
  unfold changeChartSlope
  rw [eq_div_iff hD]
  unfold changePosition changeDenom
  constructor <;> intro H <;> linarith only [H]

/-- The chart on a single segment of the fine pulse. Its derivative is the
angular part of the two-dimensional Jacobian. -/
theorem hasDerivAt_changeChartSlope {a A e E s z c C r R : ℝ} (hD : changeDenom e E s z r R ≠ 0) :
    HasDerivAt (changeChartSlope a A e E s z c C r)
      (z*changeChartSlope a A e E s z c C r R / changeDenom e E s z r R) R := by
  let B := a+A+s*c+z*C
  let D := 4-e-E-s*r
  have h := (hasDerivAt_const R B).div
    ((hasDerivAt_const R D).sub ((hasDerivAt_id R).const_mul z)) hD
  change HasDerivAt (fun u => B/(D-z*u)) (z*(B/(D-z*R))/(D-z*R)) R
  change HasDerivAt (fun u => B/(D-z*u)) ((0*(D-z*R)-B*(0-z*1))/(D-z*R)^2) R at h
  convert h using 1
  field_simp [show D-z*R ≠ 0 from hD]
  ring

/-- On a single pair of segments the angular derivative multiplied by
the spatial derivative sp is exactly s z p² / D. -/
theorem changeChart_jacobian (a A e E s z c C r R : ℝ) :
    s*changeChartSlope a A e E s z c C r R *
      (z*changeChartSlope a A e E s z c C r R / changeDenom e E s z r R) =
        s*z*(changeChartSlope a A e E s z c C r R)^2/changeDenom e E s z r R := by ring

theorem integral_changeChartSlope {a A e E s z c C r v w : ℝ} (hvw : v ≤ w)
    (hD : ∀ R ∈ Icc v w, 0 < changeDenom e E s z r R)
    (hB : 0 ≤ a+A+s*c+z*C) (hz : 0 ≤ z) (F : ℝ → ℝ) :
    (∫ p in (changeChartSlope a A e E s z c C r v)..(changeChartSlope a A e E s z c C r w),
      s*p*F p) =
      ∫ R in v..w, s*z*(changeChartSlope a A e E s z c C r R)^2/changeDenom e E s z r R *
        F (changeChartSlope a A e E s z c C r R) := by
  let P := changeChartSlope a A e E s z c C r
  let D := changeDenom e E s z r
  have hd (R : ℝ) (hm : R ∈ Icc v w) :
      HasDerivAt P (z*P R/D R) R := hasDerivAt_changeChartSlope (hD R hm).ne'
  have hh (R : ℝ) (hm : R ∈ Ioo (min v w) (max v w)) : R ∈ Icc v w := by
    simpa only [min_eq_left hvw,max_eq_right hvw] using Ioo_subset_Icc_self hm
  have HC : ContinuousOn P (uIcc v w) := by
    rw [uIcc_of_le hvw]
    exact fun R hm => (hd R hm).continuousAt.continuousWithinAt
  have H := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := fun p => s*p*F p)
    HC (fun R hm => hd R (hh R hm)) (fun R hm => div_nonneg (mul_nonneg hz
    (div_nonneg hB (hD _ (hh R hm)).le)) (hD _ (hh R hm)).le)
  rw [← H]
  apply intervalIntegral.integral_congr
  intro R _
  change s*P R*F (P R)*(z*P R/D R) = s*z*(P R)^2/D R*F (P R)
  ring

/-- The angular fine-band test is exactly an interval of chart slopes. -/
theorem changeChart_band_iff {B D z C Rlo Rhi p : ℝ} (hz : 0 < z)
    (hlo : 0 < D-z*Rlo) (hhi : 0 < D-z*Rhi) :
    (D*p-B)/z ∈ Ioc (C+p*Rlo) (C+p*Rhi) ↔
      p ∈ Ioc ((B+z*C)/(D-z*Rlo)) ((B+z*C)/(D-z*Rhi)) := by
  simp only [mem_Ioc,lt_div_iff₀ hz,div_le_iff₀ hz,div_lt_iff₀ hlo,le_div_iff₀ hhi]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

/-- Signed segment integration. Its total mass cancels exactly. -/
def segmentIntegral (f : ℝ → ℝ → ℝ) : ℝ :=
  (∫ r in (-1/2:ℝ)..(1/2:ℝ), f (1/2) r) -
  (∫ r in (0:ℝ)..(1/2:ℝ), f (1/4) r) -
  (∫ r in (-1/2:ℝ)..(0:ℝ), f (3/4) r)

theorem segmentIntegral_const (A : ℝ) : segmentIntegral (fun _ _ => A) = 0 := by
  simp [segmentIntegral,smul_eq_mul]
  ring

/-- Replacing one interval pulse by its signed segment coordinates uses
only affine substitution in the spatial variable. -/
theorem integral_changeBand_affine {u v a q : ℝ} (huv : u ≤ v) (hq : 0 < q) (F : ℝ → ℝ) :
    (∫ y, changeBand (a+q*u) (a+q*v) y * F y) =
      q * ∫ r in u..v, F (a+q*r) := by
  have he (y : ℝ) : changeBand (a+q*u) (a+q*v) y * F y =
      (Ioc (a+q*u) (a+q*v)).indicator F y := by
    by_cases hy : y ∈ Ioc (a+q*u) (a+q*v) <;> simp [changeBand,hy]
  have huv' : a+q*u ≤ a+q*v := add_le_add_right (mul_le_mul_of_nonneg_left huv hq.le) a
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le huv']
  have H := intervalIntegral.integral_comp_add_mul (a := u) (b := v) F hq.ne' a
  rw [H,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hq.ne',one_mul]

end Favard
