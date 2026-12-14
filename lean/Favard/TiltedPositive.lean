import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The weighted spatial positive-moment criterion for finite affine digit laws. -/

noncomputable section
open MeasureTheory Set Filter Finset
namespace Favard.TiltedPositive

abbrev window : Set ℝ := Icc (-1) 1

def one : ℝ → ℝ := window.indicator fun _ => 1

structure Weight (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  bounded : ∃ M, ∀ x, f x ≤ M

structure Profile (f : ℝ → ℝ) : Prop extends Weight f where
  vanish : ∀ x ∉ window, f x = 0

theorem profile_one : Profile one := by
  refine ⟨⟨measurable_const.indicator measurableSet_Icc, ?_, 1, ?_⟩, ?_⟩
  · intro x; by_cases hx : x ∈ window <;> simp [one, hx]
  · intro x; by_cases hx : x ∈ window <;> simp [one, hx]
  · intro x hx; simp [one, hx]

theorem Profile.integrable {f : ℝ → ℝ} (hf : Profile f) : Integrable f := by
  obtain ⟨M,hM⟩ := hf.bounded
  have hI : Integrable (window.indicator (fun _ => M)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (isCompact_Icc.measure_lt_top.ne))
  refine hI.mono' hf.meas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ window
  · simpa [Real.norm_eq_abs, abs_of_nonneg (hf.nonneg x), hx] using hM x
  · simp [hf.vanish x hx, hx]

theorem Weight.mul_integrable {H Q : ℝ → ℝ} (hH : Weight H) (hQ : Integrable Q) :
    Integrable (fun x => H x * Q x) := by
  obtain ⟨K,hK⟩ := hH.bounded
  refine hQ.bdd_mul hH.meas.aestronglyMeasurable (c := K) (ae_of_all _ fun x => ?_)
  simpa [Real.norm_eq_abs, abs_of_nonneg (hH.nonneg x)] using hK x

variable {ι : Type*} [Fintype ι]

/-- The spatial transfer includes the dilation factor four. -/
def op (p s : ι → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  4 * ∑ d, p d * f (4*x+s d)

def adj (p s : ι → ℝ) (H : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ d, p d * H ((y-s d)/4)

theorem Profile.next {p s : ι → ℝ} (hp : ∀ d, 0 ≤ p d) (hs : ∀ d, |s d| ≤ 3)
    {f : ℝ → ℝ} (hf : Profile f) : Profile (op p s f) := by
  obtain ⟨M,hM⟩ := hf.bounded
  refine ⟨⟨?_, ?_, 4 * ∑ d, p d * M, ?_⟩, ?_⟩
  · unfold op
    exact measurable_const.mul (Finset.measurable_sum _ fun d _ =>
      measurable_const.mul (hf.meas.comp (by fun_prop)))
  · intro x
    exact mul_nonneg (by norm_num) (sum_nonneg fun d _ => mul_nonneg (hp d) (hf.nonneg _))
  · intro x
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hM _) (hp d)) (by norm_num)
  · intro x hx
    have hout (d : ι) : 4*x+s d ∉ window := by
      intro h
      have hb := abs_le.mp (hs d)
      exact hx ⟨by linarith only [h.1,hb.2], by linarith only [h.2,hb.1]⟩
    simp [op, hf.vanish _ (hout _)]

theorem profile_iterate {p s : ι → ℝ} (hp : ∀ d, 0 ≤ p d) (hs : ∀ d, |s d| ≤ 3)
    {f : ℝ → ℝ} (hf : Profile f) (b : ℕ) : Profile (((op p s)^[b]) f) := by
  induction b with
  | zero => exact hf
  | succ b ih => rw [Function.iterate_succ_apply']; exact ih.next hp hs

def density (q : ℕ) (g f : ℝ → ℝ) (x : ℝ) : ℝ := f x * (f x / g x)^q

def coeff (q : ℕ) (p s : ι → ℝ) (V g : ℝ → ℝ) (x : ℝ) : ℝ :=
  V x * (op p s g x / g x)^q

def J (q : ℕ) (V g f : ℝ → ℝ) : ℝ := ∫ x, V x * density q g f x

/-- The certificate inequality is on the interior, up to a Lebesgue null set. -/
def Row (q : ℕ) (p s : ι → ℝ) (ρ : ℝ) (V g : ℝ → ℝ) : Prop :=
  ∀ᵐ y ∂volume.restrict (Ioo (-1 : ℝ) 1), adj p s (coeff q p s V g) y ≤ ρ * V y

private theorem ratio_bound {g f : ℝ → ℝ} (hg : Profile g) (hf : Profile f)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hlo : ∀ x ∈ window, ℓ ≤ g x) :
    ∃ K, 0 ≤ K ∧ ∀ x, f x / g x ≤ K := by
  obtain ⟨M,hM⟩ := hf.bounded
  have hM₀ := (hf.nonneg 0).trans (hM 0)
  refine ⟨M/ℓ, div_nonneg hM₀ hℓ.le, fun x => ?_⟩
  by_cases hx : x ∈ window
  · exact div_le_div₀ hM₀ (hM x) hℓ (hlo x hx)
  · simpa [hg.vanish x hx] using div_nonneg hM₀ hℓ.le

private theorem profile_density (q : ℕ) {g f : ℝ → ℝ} (hg : Profile g) (hf : Profile f)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hlo : ∀ x ∈ window, ℓ ≤ g x) : Profile (density q g f) := by
  obtain ⟨K,_,hK⟩ := ratio_bound hg hf hℓ hlo
  obtain ⟨M,hM⟩ := hf.bounded
  have hR x := div_nonneg (hf.nonneg x) (hg.nonneg x)
  refine ⟨⟨hf.meas.mul ((hf.meas.div hg.meas).pow_const q), ?_, M*K^q, ?_⟩, ?_⟩
  · exact fun x => mul_nonneg (hf.nonneg x) (pow_nonneg (hR x) _)
  · exact fun x => mul_le_mul (hM x) (pow_le_pow_left₀ (hR x) (hK x) _)
      (pow_nonneg (hR x) _) ((hf.nonneg x).trans (hM x))
  · intro x hx; simp [density, hf.vanish x hx]

private theorem weight_coeff (q : ℕ) {p s : ι → ℝ} (hp : ∀ d, 0 ≤ p d)
    (hs : ∀ d, |s d| ≤ 3) {V g : ℝ → ℝ} (hV : Weight V) (hg : Profile g)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hlo : ∀ x ∈ window, ℓ ≤ g x) : Weight (coeff q p s V g) := by
  have hnext := hg.next hp hs
  obtain ⟨K,_,hK⟩ := ratio_bound hg hnext hℓ hlo
  obtain ⟨M,hM⟩ := hV.bounded
  have hR x := div_nonneg (hnext.nonneg x) (hg.nonneg x)
  refine ⟨hV.meas.mul ((hnext.meas.div hg.meas).pow_const q), ?_, M*K^q, ?_⟩
  · exact fun x => mul_nonneg (hV.nonneg x) (pow_nonneg (hR x) _)
  · exact fun x => mul_le_mul (hM x) (pow_le_pow_left₀ (hR x) (hK x) _)
      (pow_nonneg (hR x) _) ((hV.nonneg x).trans (hM x))

private theorem Weight.adj_weight {p s : ι → ℝ} (hp : ∀ d, 0 ≤ p d)
    {H : ℝ → ℝ} (hH : Weight H) : Weight (adj p s H) := by
  obtain ⟨M,hM⟩ := hH.bounded
  refine ⟨?_, ?_, ∑ d, p d * M, ?_⟩
  · unfold adj
    exact Finset.measurable_sum _ fun d _ => measurable_const.mul (hH.meas.comp (by fun_prop))
  · exact fun x => sum_nonneg fun d _ => mul_nonneg (hp d) (hH.nonneg _)
  · exact fun x => sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hM _) (hp d)

private theorem jensen (q : ℕ) (a b : ι → ℝ) (ha : ∀ d, 0 ≤ a d) (hb : ∀ d, 0 ≤ b d)
    (hab : ∀ d, b d = 0 → a d = 0) :
    (∑ d, a d)^(q+1) ≤ (∑ d, b d)^q * ∑ d, a d * (a d/b d)^q := by
  let B := ∑ d, b d
  have hB : 0 ≤ B := sum_nonneg fun d _ => hb d
  by_cases hB₀ : B = 0
  · have hb₀ : ∀ i, b i = 0 := fun i =>
      le_antisymm ((single_le_sum (fun j _ => hb j) (mem_univ i) : b i ≤ B).trans_eq hB₀) (hb i)
    simp [fun i => hab i (hb₀ i), pow_succ]
  · have hpos := lt_of_le_of_ne hB (Ne.symm hB₀)
    have hratio (i : ι) : b i/B * (a i/b i) = a i/B := by
      by_cases hi : b i = 0
      · simp [hi, hab i hi]
      · field_simp
    have hpow (i : ι) : b i/B * (a i/b i)^(q+1) = (a i * (a i/b i)^q)/B := by
      rw [pow_succ', ← mul_assoc, hratio]
      ring
    have h := (convexOn_pow (𝕜 := ℝ) (q+1)).map_sum_le (t := Finset.univ)
      (w := fun i => b i/B) (p := fun i => a i/b i)
      (fun i _ => div_nonneg (hb i) hB)
      (by rw [← sum_div]; exact div_self hB₀)
      (fun i _ => div_nonneg (ha i) (hb i))
    simp only [smul_eq_mul, hratio, hpow, ← sum_div] at h
    calc
      _ = B^(q+1) * (((∑ d, a d)/B)^(q+1)) := by
        rw [← mul_pow]
        congr 1
        field_simp
      _ ≤ B^(q+1) * ((∑ d, a d * (a d/b d)^q)/B) :=
        mul_le_mul_of_nonneg_left h (pow_nonneg hB _)
      _ = _ := by
        rw [pow_succ]
        field_simp
        simp only [B, mul_comm]

/-- Jensen with digit weights proportional to the value of the comparison profile. -/
theorem pow_op_le (q : ℕ) {p s : ι → ℝ} (hp : ∀ d, 0 ≤ p d)
    {g f : ℝ → ℝ} (hg : Profile g) (hf : Profile f)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hlo : ∀ x ∈ window, ℓ ≤ g x) (x : ℝ) :
    (op p s f x)^(q+1) ≤ (op p s g x)^q * op p s (density q g f) x := by
  let a (d : ι) := 4 * p d * f (4*x+s d)
  let b (d : ι) := 4 * p d * g (4*x+s d)
  have hmul (d : ι) : 0 ≤ 4 * p d := mul_nonneg (by norm_num) (hp d)
  have ha (d : ι) : 0 ≤ a d := mul_nonneg (hmul d) (hf.nonneg _)
  have hb (d : ι) : 0 ≤ b d := mul_nonneg (hmul d) (hg.nonneg _)
  have hab (d : ι) (hd : b d = 0) : a d = 0 := by
    rcases mul_eq_zero.mp hd with h | h
    · exact mul_eq_zero.mpr (Or.inl h)
    · have hx : 4*x+s d ∉ window := fun hx => (ne_of_gt (hℓ.trans_le (hlo _ hx))) h
      simp [a, hf.vanish _ hx]
  have hsum (F : ℝ → ℝ) : (∑ d, 4 * p d * F (4*x+s d)) = op p s F x := by
    simp only [op, mul_sum, mul_assoc]
  have hterm (d : ι) : a d * (a d/b d)^q = 4 * p d * density q g f (4*x+s d) := by
    by_cases hd : 4 * p d = 0
    · simp [a, hd]
    · dsimp only [a, b, density]
      rw [mul_div_mul_left _ _ hd, mul_assoc]
  simpa only [hterm, hsum, a, b] using jensen q a b ha hb hab

private theorem perspective_le (q : ℕ) {p s : ι → ℝ} (hp : ∀ d, 0 ≤ p d)
    {g f : ℝ → ℝ} (hg : Profile g) (hf : Profile f)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hlo : ∀ x ∈ window, ℓ ≤ g x) (x : ℝ) :
    density q g (op p s f) x ≤ (op p s g x / g x)^q * op p s (density q g f) x := by
  have h := mul_le_mul_of_nonneg_right (pow_op_le q (s := s) hp hg hf hℓ hlo x)
    (pow_nonneg (inv_nonneg.mpr (hg.nonneg x)) q)
  simpa only [density, div_eq_mul_inv, mul_pow, pow_succ', mul_assoc, mul_left_comm, mul_comm] using h

private theorem affine_substitution (s : ℝ) (H Q : ℝ → ℝ) :
    (∫ x, H x * Q (4*x+s)) = (1/4 : ℝ) * ∫ y, H ((y-s)/4) * Q y := by
  let F := fun y => H ((y-s)/4) * Q y
  have he (x : ℝ) : H x * Q (4*x+s) = F (4*x+s) := by
    dsimp [F]
    rw [show (4*x+s-s)/4 = x by ring]
  simp_rw [he]
  change (∫ x, (fun v => F (v+s)) (4*x)) = _
  rw [Measure.integral_comp_mul_left (fun v => F (v+s)) 4, integral_add_right_eq_self]
  norm_num [F, smul_eq_mul]

/-- In an adjoint branch the Jacobian exactly cancels the transfer factor four. -/
theorem adjoint (p s : ι → ℝ) {H Q : ℝ → ℝ} (hH : Weight H) (hQ : Integrable Q) :
    (∫ x, H x * op p s Q x) = ∫ y, adj p s H y * Q y := by
  have hforward (d : ι) : Integrable (fun x => p d * (H x * Q (4*x+s d))) :=
    (hH.mul_integrable ((hQ.comp_add_right (s d)).comp_mul_left' (by norm_num : (4:ℝ) ≠ 0))).const_mul _
  have hinverse (d : ι) : Integrable (fun y => p d * (H ((y-s d)/4) * Q y)) := by
    apply Integrable.const_mul
    apply Weight.mul_integrable (H := fun y => H ((y-s d)/4)) _ hQ
    obtain ⟨K,hK⟩ := hH.bounded
    exact ⟨hH.meas.comp (by fun_prop), fun y => hH.nonneg _, K, fun y => hK _⟩
  have he (x : ℝ) : H x * op p s Q x = 4 * ∑ d, p d * (H x * Q (4*x+s d)) := by
    rw [op, mul_left_comm, mul_sum]
    exact congrArg (fun v : ℝ => 4 * v) (sum_congr rfl fun d _ => by ring)
  have he' (y : ℝ) : adj p s H y * Q y = ∑ d, p d * (H ((y-s d)/4) * Q y) := by
    simp only [adj, sum_mul, mul_assoc]
  simp_rw [he, he']
  rw [integral_const_mul, integral_finsetSum _ (fun d _ => hforward d),
    integral_finsetSum _ (fun d _ => hinverse d)]
  simp_rw [integral_const_mul, affine_substitution]
  rw [mul_sum]
  exact sum_congr rfl fun d _ => by ring

private theorem ae_interior : ∀ᵐ x ∂volume, x ∈ window → x ∈ Ioo (-1 : ℝ) 1 := by
  have hn (a : ℝ) : ∀ᵐ x ∂volume, x ≠ a := by rw [ae_iff]; simp
  filter_upwards [hn (-1), hn 1] with x hx₁ hx₂ hx
  exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hx₁), lt_of_le_of_ne hx.2 hx₂⟩

theorem contraction (q : ℕ) {p s : ι → ℝ} (hp : ∀ d, 0 ≤ p d)
    (hs : ∀ d, |s d| ≤ 3) {V g f : ℝ → ℝ} (hV : Weight V)
    (hg : Profile g) (hf : Profile f) {ℓ ρ : ℝ} (hℓ : 0 < ℓ)
    (hlo : ∀ x ∈ window, ℓ ≤ g x) (hrow : Row q p s ρ V g) :
    J q V g (op p s f) ≤ ρ * J q V g f := by
  let H := coeff q p s V g
  let Q := density q g f
  have hH : Weight H := weight_coeff q hp hs hV hg hℓ hlo
  have hQ : Profile Q := profile_density q hg hf hℓ hlo
  have hr := (ae_restrict_iff' measurableSet_Ioo).mp hrow
  calc
    _ ≤ ∫ x, H x * op p s Q x := by
      apply integral_mono (hV.mul_integrable (profile_density q hg (hf.next hp hs) hℓ hlo).integrable)
        (hH.mul_integrable (hQ.next hp hs).integrable)
      intro x
      simpa only [H, Q, coeff, mul_assoc] using
        mul_le_mul_of_nonneg_left (perspective_le q hp hg hf hℓ hlo x) (hV.nonneg x)
    _ = ∫ y, adj p s H y * Q y := adjoint p s hH hQ.integrable
    _ ≤ ∫ y, ρ * (V y * Q y) := by
      apply integral_mono_ae ((hH.adj_weight hp).mul_integrable hQ.integrable)
        ((hV.mul_integrable hQ.integrable).const_mul _)
      filter_upwards [hr, ae_interior] with y hy hi
      by_cases hx : y ∈ window
      · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hy (hi hx)) (hQ.nonneg y)
      · simp [hQ.vanish y hx]
    _ = _ := integral_const_mul _ _

theorem iterate_bound (q b : ℕ) {p s : ι → ℝ} (hp : ∀ d, 0 ≤ p d)
    (hs : ∀ d, |s d| ≤ 3) {V g f : ℝ → ℝ} (hV : Weight V)
    (hg : Profile g) (hf : Profile f) {ℓ ρ : ℝ} (hℓ : 0 < ℓ)
    (hlo : ∀ x ∈ window, ℓ ≤ g x) (hρ : 0 ≤ ρ) (hrow : Row q p s ρ V g) :
    J q V g (((op p s)^[b]) f) ≤ ρ^b * J q V g f := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (contraction q hp hs hV hg (profile_iterate hp hs hf b) hℓ hlo hrow).trans
      (mul_le_mul_of_nonneg_left ih hρ)

/-- The unweighted moment has a prefactor determined by the fixed profiles. -/
theorem moment_le (q b : ℕ) {p s : ι → ℝ} (hp : ∀ d, 0 ≤ p d)
    (hs : ∀ d, |s d| ≤ 3) {V g : ℝ → ℝ} (hV : Weight V) (hg : Profile g)
    {ℓ G v ρ : ℝ} (hℓ : 0 < ℓ) (hlo : ∀ x ∈ window, ℓ ≤ g x)
    (hG : 0 ≤ G) (hup : ∀ x ∈ window, g x ≤ G) (hv : 0 < v)
    (hVlo : ∀ x ∈ Ioo (-1 : ℝ) 1, v ≤ V x) (hρ : 0 ≤ ρ) (hrow : Row q p s ρ V g) :
    let f := ((op p s)^[b]) one
    Integrable (fun x => (f x)^(q+1)) ∧
      (∫ x, (f x)^(q+1)) ≤ ((G^q/v) * J q V g one) * ρ^b := by
  let f := ((op p s)^[b]) one
  have hf : Profile f := profile_iterate hp hs profile_one b
  have hQ := profile_density q hg hf hℓ hlo
  obtain ⟨M,hM⟩ := hf.bounded
  have hI : Integrable (fun x => (f x)^(q+1)) := by
    apply Profile.integrable
    refine ⟨⟨hf.meas.pow_const _, fun x => pow_nonneg (hf.nonneg x) _, M^(q+1), ?_⟩, ?_⟩
    · exact fun x => pow_le_pow_left₀ (hf.nonneg x) (hM x) _
    · intro x hx; simp [hf.vanish x hx, pow_succ]
  change Integrable (fun x => (f x)^(q+1)) ∧ _
  refine ⟨hI, ?_⟩
  have hscale : 0 ≤ G^q/v := div_nonneg (pow_nonneg hG _) hv.le
  calc
    _ ≤ ∫ x, (G^q/v) * (V x * density q g f x) := by
      apply integral_mono_ae hI ((hV.mul_integrable hQ.integrable).const_mul _)
      filter_upwards [ae_interior] with x hi
      by_cases hx : x ∈ window
      · have hg₀ := (hℓ.trans_le (hlo x hx)).ne'
        have h₁ : (g x)^q ≤ G^q := pow_le_pow_left₀ (hg.nonneg x) (hup x hx) _
        have h₂ : v * (g x)^q ≤ G^q * V x :=
          (mul_le_mul (hVlo x (hi hx)) h₁ (pow_nonneg (hg.nonneg x) _) (hV.nonneg x)).trans_eq
            (mul_comm _ _)
        have he : (f x)^(q+1) = (g x)^q * density q g f x := by
          unfold density
          rw [div_pow, pow_succ']
          field_simp [pow_ne_zero q hg₀]
        rw [he, div_mul_eq_mul_div, le_div_iff₀ hv]
        simpa only [mul_assoc, mul_comm, mul_left_comm] using
          mul_le_mul_of_nonneg_right h₂ (hQ.nonneg x)
      · simp [hf.vanish x hx, density, pow_succ]
    _ = (G^q/v) * J q V g f := integral_const_mul _ _
    _ ≤ (G^q/v) * (ρ^b * J q V g one) :=
      mul_le_mul_of_nonneg_left (iterate_bound q b hp hs hV hg profile_one hℓ hlo hρ hrow) hscale
    _ = _ := by ring

/-- A pointwise upper profile gives a positive-moment row with constant weight. -/
theorem row_of_upper (q : ℕ) {p s : ι → ℝ} (hp : ∀ d, 0 ≤ p d)
    (hpsum : ∑ d, p d = 1) {g : ℝ → ℝ} (hg : Profile g)
    {K : ℝ} (hK : 0 ≤ K) (hupper : ∀ x, op p s g x ≤ K * g x) :
    Row q p s (K^q) (fun _ => 1) g := by
  have hratio (x : ℝ) : op p s g x / g x ≤ K := by
    rcases eq_or_lt_of_le (hg.nonneg x) with hx | hx
    · simpa [← hx] using hK
    · exact (div_le_iff₀ hx).mpr (hupper x)
  refine ae_of_all _ fun y => ?_
  have hterm (d : ι) :
      p d * coeff q p s (fun _ => 1) g ((y-s d)/4) ≤ p d * K^q := by
    unfold coeff
    rw [one_mul]
    apply mul_le_mul_of_nonneg_left _ (hp d)
    apply pow_le_pow_left₀ _ (hratio _) _
    refine div_nonneg ?_ (hg.nonneg _)
    exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => mul_nonneg (hp i) (hg.nonneg _))
  calc
    adj p s (coeff q p s (fun _ => 1) g) y ≤ ∑ d, p d * K^q :=
      sum_le_sum fun d _ => hterm d
    _ = K^q * 1 := by rw [← sum_mul, hpsum, one_mul, mul_one]

theorem moment_le_of_upper (q b : ℕ) {p s : ι → ℝ} (hp : ∀ d, 0 ≤ p d)
    (hpsum : ∑ d, p d = 1) (hs : ∀ d, |s d| ≤ 3) {g : ℝ → ℝ} (hg : Profile g)
    {ℓ G K : ℝ} (hℓ : 0 < ℓ) (hlo : ∀ x ∈ window, ℓ ≤ g x)
    (hG : 0 ≤ G) (hup : ∀ x ∈ window, g x ≤ G) (hK : 0 ≤ K)
    (hupper : ∀ x, op p s g x ≤ K * g x) :
    let f := ((op p s)^[b]) one
    Integrable (fun x => (f x)^(q+1)) ∧
      (∫ x, (f x)^(q+1)) ≤ (G^q * J q (fun _ => 1) g one) * (K^q)^b := by
  have hV : Weight (fun _ => (1 : ℝ)) :=
    ⟨measurable_const, fun _ => zero_le_one, 1, fun _ => le_rfl⟩
  simpa only [div_one] using
    moment_le q b hp hs hV hg hℓ hlo hG hup one_pos (fun _ _ => le_rfl) (pow_nonneg hK q)
      (row_of_upper q hp hpsum hg hK hupper)

/-- The support indicator gives an elementary moment bound for any normalized law. -/
theorem moment_le_normalized (q b : ℕ) {p s : ι → ℝ} (hp : ∀ d, 0 ≤ p d)
    (hpsum : ∑ d, p d = 1) (hs : ∀ d, |s d| ≤ 3) :
    let f := ((op p s)^[b]) one
    Integrable (fun x => (f x)^(q+1)) ∧
      (∫ x, (f x)^(q+1)) ≤ 2 * ((4:ℝ)^q)^b := by
  have h₁ (x : ℝ) : one x ≤ 1 := by by_cases hx : x ∈ window <;> simp [one, hx]
  have h₄ (x : ℝ) : op p s one x ≤ 4 * one x := by
    by_cases hx : x ∈ window
    · have he : one x = 1 := by simp [one, hx]
      rw [he]
      unfold op
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (sum_le_sum fun d _ => mul_le_of_le_one_right (hp d) (h₁ _)).trans_eq hpsum
    · simp [(profile_one.next hp hs).vanish x hx, profile_one.vanish x hx]
  have hJ : J q (fun _ => 1) one one = 2 := by
    have he (x : ℝ) : (1:ℝ) * density q one one x = one x := by
      by_cases hx : x ∈ window <;> simp [density, one, hx]
    unfold J
    simp_rw [he]
    rw [one, integral_indicator measurableSet_Icc, setIntegral_const, measureReal_def, Real.volume_Icc]
    norm_num [smul_eq_mul]
  simpa only [one_pow, one_mul, hJ] using
    moment_le_of_upper q b hp hpsum hs profile_one one_pos
      (fun x hx => by simp [one, hx]) zero_le_one (fun x _ => h₁ x) (by norm_num) h₄

end Favard.TiltedPositive
