import Favard.DualSpatial
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Positive real inverse moments for the existing spatial transfer and adjoint. -/
noncomputable section
open MeasureTheory Set Filter
namespace Favard.DualSpatialReal

open DualSpatial

def density (p : ℝ) (g f : ℝ → ℝ) (x : ℝ) := g x * (g x / f x)^p

/-- The finite perspective Jensen inequality, including zero digit values. -/
theorem finite_jensen {ι : Type*} [Fintype ι] (p : ℝ) (hp : 0 ≤ p) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hab : ∀ i, b i = 0 → a i = 0)
    (hB : 0 < ∑ i, b i) :
    (∑ i, a i) * ((∑ i, a i)/(∑ i, b i))^p ≤ ∑ i, a i * (a i/b i)^p := by
  let B := ∑ i, b i
  have hB' : B ≠ 0 := hB.ne'
  have hstep (i : ι) : b i/B * (a i/b i) = a i/B := by
    by_cases h : b i = 0
    · simp [h, hab i h]
    · field_simp
  have hpow (i : ι) : b i/B * (a i/b i)^(p+1) = (a i * (a i/b i)^p)/B := by
    rw [Real.rpow_add_of_nonneg (div_nonneg (ha i) (hb i)) hp zero_le_one, Real.rpow_one]
    calc
      _ = (b i/B * (a i/b i)) * (a i/b i)^p := by ring
      _ = _ := by rw [hstep]; ring
  have h := (convexOn_rpow (show 1 ≤ p+1 by linarith)).map_sum_le (t := Finset.univ)
    (w := fun i => b i/B) (p := fun i => a i/b i)
    (fun i _ => div_nonneg (hb i) hB.le)
    (by rw [← Finset.sum_div]; exact div_self hB')
    (fun i _ => div_nonneg (ha i) (hb i))
  simp only [smul_eq_mul, hstep, hpow, ← Finset.sum_div] at h
  have h' := (le_div_iff₀ hB).mp h
  change (∑ i, a i) * ((∑ i, a i)/B)^p ≤ _
  calc
    (∑ i, a i) * ((∑ i, a i)/(∑ i, b i))^p =
        B * ((∑ i, a i)/B)^(p+1) := by
      rw [Real.rpow_add_of_nonneg (div_nonneg (Finset.sum_nonneg (fun i _ => ha i)) hB.le)
        hp zero_le_one, Real.rpow_one]
      change (∑ i, a i) * ((∑ i, a i)/B)^p = B * (((∑ i, a i)/B)^p * ((∑ i, a i)/B))
      calc
        _ = (((∑ i, a i)/B)*B) * ((∑ i, a i)/B)^p := by rw [div_mul_cancel₀ _ hB']
        _ = _ := by ring
    _ ≤ _ := by simpa only [B, mul_comm] using h'

theorem density_nonneg (p : ℝ) {f g : ℝ → ℝ} (hf : Comparable f) (hg : Comparable g) (x : ℝ) :
    0 ≤ density p g f x :=
  mul_nonneg (hg.nonneg x) (Real.rpow_nonneg (div_nonneg (hg.nonneg x) (hf.nonneg x)) _)

theorem perspective_step (p : ℝ) (hp : 0 ≤ p) {u : ℝ} (hl : 1 ≤ u) (hu : u ≤ 3/2)
    {f g : ℝ → ℝ} (hf : Comparable f) (hg : Comparable g) (x : ℝ) :
    density p g (L u f) x ≤
      (g x / L u g x)^(p+1) * ((∑ d : Digit, density p g f (4*x+shift u d))/4) := by
  let A := fun d : Digit => g (4*x+shift u d)
  let B := fun d : Digit => f (4*x+shift u d)
  have ha : ∀ d, 0 ≤ A d := fun d => hg.nonneg _
  have hb : ∀ d, 0 ≤ B d := fun d => hf.nonneg _
  have hr : 0 ≤ g x / L u g x := div_nonneg (hg.nonneg _) ((hg.next hl hu).nonneg _)
  by_cases hx : tent x = 0
  · have he : p+1 ≠ 0 := by linarith
    simp [density, hg.zero hx, Real.zero_rpow he]
  have htx := lt_of_le_of_ne (tent_nonneg x) (Ne.symm hx)
  have hLg := (hg.next hl hu).pos htx
  have hLf := (hf.next hl hu).pos htx
  have hsB : 0 < ∑ d, B d := by
    rw [L_eq_sum] at hLf
    dsimp [B]; linarith
  have hj := finite_jensen p hp A B ha hb (by
    intro i hi
    apply hg.zero
    by_contra h
    exact (hf.pos (lt_of_le_of_ne (tent_nonneg _) (Ne.symm h))).ne' hi) hsB
  have hsA : (∑ d, A d) = 4 * L u g x := by dsimp [A]; rw [L_eq_sum]; ring
  have hsB' : (∑ d, B d) = 4 * L u f x := by dsimp [B]; rw [L_eq_sum]; ring
  rw [hsA, hsB', mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0)] at hj
  change 4 * L u g x * (L u g x / L u f x)^p ≤ ∑ d, density p g f (4*x+shift u d) at hj
  have hh : L u g x * (L u g x / L u f x)^p ≤
      (∑ d, density p g f (4*x+shift u d))/4 := by linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hr (p+1)))
  have hratio (xg : ℝ) : xg / L u f x = (xg / L u g x) * (L u g x / L u f x) := by
    field_simp [hLg.ne', hLf.ne']
  rw [density, hratio (g x), Real.mul_rpow hr (div_nonneg hLg.le hLf.le),
    Real.rpow_add_of_nonneg hr hp zero_le_one, Real.rpow_one]
  calc
    _ = ((g x / L u g x) * L u g x) *
        ((g x / L u g x)^p * (L u g x / L u f x)^p) := by
      rw [div_mul_cancel₀ _ hLg.ne']
    _ = _ := by ring

theorem integrable_density (p : ℝ) (hp : 0 ≤ p) {f g : ℝ → ℝ} (hf : Comparable f) (hg : Comparable g) :
    Integrable (density p g f) := by
  obtain ⟨K,hK,h⟩ := ratio_bounded hg hf
  apply hg.integrable.mul_bdd ((hg.meas.div hf.meas).pow_const p).aestronglyMeasurable (c := K^p)
  refine .of_forall fun x => ?_
  change ‖(g x / f x)^p‖ ≤ K^p
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (div_nonneg (hg.nonneg x) (hf.nonneg x)) p)]
  exact Real.rpow_le_rpow (div_nonneg (hg.nonneg x) (hf.nonneg x)) (h x) hp

def coeff (p : ℝ) (u : ℝ) (a g : ℝ → ℝ) (x : ℝ) :=
  a x * (g x / L u g x)^(p+1)

theorem coeff_weight (p : ℝ) (hp : 0 ≤ p) {u : ℝ} (hl : 1 ≤ u) (hu : u ≤ 3/2)
    {a g : ℝ → ℝ} (ha : Weight a) (hg : Comparable g) : Weight (coeff p u a g) := by
  obtain ⟨M,hM⟩ := ha.bounded
  obtain ⟨K,_,hK⟩ := ratio_bounded hg (hg.next hl hu)
  have hr x := div_nonneg (hg.nonneg x) ((hg.next hl hu).nonneg x)
  exact ⟨ha.meas.mul ((hg.meas.div (measurable_L hg.meas u)).pow_const _),
    fun x => mul_nonneg (ha.nonneg x) (Real.rpow_nonneg (hr x) _),
    M*K^(p+1), fun x => mul_le_mul (hM x) (Real.rpow_le_rpow (hr x) (hK x) (by positivity))
      (Real.rpow_nonneg (hr x) _) ((ha.nonneg x).trans (hM x))⟩

def J (p : ℝ) (a g f : ℝ → ℝ) := ∫ x, a x * density p g f x

/-- The paper's dual inequality is required only almost everywhere in the open support. -/
def Row (p : ℝ) (u ρ : ℝ) (a g : ℝ → ℝ) : Prop :=
  ∀ᵐ y ∂volume.restrict (Ioo (-1:ℝ) 1), dual u (coeff p u a g) y ≤ ρ * a y

theorem contraction (p : ℝ) (hp : 0 ≤ p) {u ρ : ℝ} (hl : 1 ≤ u) (hu : u ≤ 3/2) {a f g : ℝ → ℝ}
    (ha : Weight a) (hf : Comparable f) (hg : Comparable g) (hrow : Row p u ρ a g) :
    J p a g (L u f) ≤ ρ * J p a g f := by
  let H := coeff p u a g
  let Q := density p g f
  have hH : Weight H := coeff_weight p hp hl hu ha hg
  have hQ : Integrable Q := integrable_density p hp hf hg
  have hiL : Integrable (L u Q) := by
    have hi d := (hQ.comp_add_right (shift u d)).comp_mul_left' (by norm_num : (4:ℝ) ≠ 0)
    simp only [funext (L_eq_sum u Q)]
    exact (integrable_finsetSum _ fun d _ => hi d).div_const _
  have hr := (ae_restrict_iff' measurableSet_Ioo).mp hrow
  calc
    _ ≤ ∫ x, H x * L u Q x := by
      apply integral_mono (ha.mul_integrable (integrable_density p hp (hf.next hl hu) hg))
        (hH.mul_integrable hiL)
      intro x
      have h := mul_le_mul_of_nonneg_left (perspective_step p hp hl hu hf hg x) (ha.nonneg x)
      simpa [H, Q, coeff, L_eq_sum, mul_assoc] using h
    _ = ∫ y, dual u H y * Q y := adjoint u hH hQ
    _ ≤ ∫ y, ρ * (a y * Q y) := by
      apply integral_mono_ae ((hH.dual_weight u).mul_integrable hQ) ((ha.mul_integrable hQ).const_mul _)
      filter_upwards [hr] with y hy
      by_cases h : y ∈ Ioo (-1:ℝ) 1
      · simpa [mul_assoc] using mul_le_mul_of_nonneg_right (hy h) (density_nonneg p hf hg y)
      · have ht : tent y = 0 := by
          have h' : 1 ≤ |y| := by
            by_contra! hh
            exact h (abs_lt.mp hh)
          exact max_eq_right (by linarith)
        simp [Q, density, hg.zero ht]
    _ = _ := integral_const_mul _ _

theorem iterate_bound (p : ℝ) (hp : 0 ≤ p) (b : ℕ) {u ρ : ℝ} (hl : 1 ≤ u) (hu : u ≤ 3/2) (hρ : 0 ≤ ρ)
    {a g : ℝ → ℝ} (ha : Weight a) (hg : Comparable g) (hrow : Row p u ρ a g) :
    J p a g (((L u)^[b]) tent) ≤ ρ^b * J p a g tent := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (contraction p hp hl hu ha (comparable_iterate b hl hu) hg hrow).trans
      (mul_le_mul_of_nonneg_left ih hρ)


/-- A single row has one compact-interior constant simultaneously at every admissible
parameter, at all depths. The integrability assertion prevents vacuous Bochner bounds. -/
theorem interior_bound (p : ℝ) (hp₀ : 0 ≤ p) {a g : ℝ → ℝ} (ha : Weight a) (hg : Comparable g)
    {a₀ ε : ℝ} (ha₀ : 0 < a₀) (hε : 0 < ε) (_hε' : ε < 1)
    (hmin : ∀ x ∈ Icc (-1+ε) (1-ε), a₀ ≤ a x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u ρ : ℝ}, 1 ≤ u → u ≤ 3/2 → 0 ≤ ρ → Row p u ρ a g →
      ∀ b : ℕ, let f := ((L u)^[b]) tent
        IntegrableOn (fun x => (f x)⁻¹^p) (Icc (-1+ε) (1-ε)) ∧
        (∫ x in Icc (-1+ε) (1-ε), (f x)⁻¹^p) ≤ C * ρ^b := by
  obtain ⟨l,_,hl,_,hg'⟩ := hg.bounds
  let K := (a₀ * (l*ε)^(p+1))⁻¹
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K*J p a g tent, mul_nonneg hK.le
    (integral_nonneg fun x => mul_nonneg (ha.nonneg x) (density_nonneg p comparable_tent hg x)), ?_⟩
  intro u ρ h₁ h₂ hρ hrow b
  let f := ((L u)^[b]) tent
  have hf : Comparable f := comparable_iterate b h₁ h₂
  let S := Icc (-1+ε) (1-ε)
  have hi := ha.mul_integrable (integrable_density p hp₀ hf hg)
  have hp (x : ℝ) (hx : x ∈ S) : (f x)⁻¹^p ≤ K * (a x * density p g f x) := by
    have hab : |x| ≤ 1-ε := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    have hgx : l*ε ≤ g x := (mul_le_mul_of_nonneg_left
      (show ε ≤ tent x by exact le_trans (by linarith) (le_max_left _ _)) hl.le).trans (hg' x).1
    have hw : a₀*(l*ε)^(p+1) ≤ a x*(g x)^(p+1) :=
      mul_le_mul (hmin x hx) (Real.rpow_le_rpow (by positivity) hgx (by positivity))
        (by positivity) (ha.nonneg x)
    have hw' : 1 ≤ K * (a x*(g x)^(p+1)) := by
      dsimp [K]
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < a₀*(l*ε)^(p+1)), one_mul]
      exact hw
    have heq : K * (a x * density p g f x) = (K * (a x*(g x)^(p+1))) * ((f x)⁻¹^p) := by
      rw [density, Real.div_rpow (hg.nonneg x) (hf.nonneg x),
        Real.inv_rpow (hf.nonneg x), Real.rpow_add_of_nonneg (hg.nonneg x) hp₀ zero_le_one,
        Real.rpow_one, div_eq_mul_inv]
      ring
    rw [heq]
    simpa using mul_le_mul_of_nonneg_right hw' (Real.rpow_nonneg (inv_nonneg.mpr (hf.nonneg x)) p)
  have hit : IntegrableOn (fun x => (f x)⁻¹^p) S := by
    apply ((hi.const_mul K).integrableOn (s := S)).mono' (hf.meas.inv.pow_const p).aestronglyMeasurable
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    exact .of_forall fun x hx => by
      change ‖(f x)⁻¹^p‖ ≤ K * (a x * density p g f x)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (inv_nonneg.mpr (hf.nonneg x)) p)]
      exact hp x hx
  refine ⟨hit, ?_⟩
  calc
    _ ≤ ∫ x in S, K * (a x * density p g f x) :=
      setIntegral_mono_on hit (hi.const_mul K).integrableOn measurableSet_Icc hp
    _ ≤ ∫ x, K * (a x * density p g f x) := setIntegral_le_integral (hi.const_mul K)
      (.of_forall fun x => mul_nonneg hK.le (mul_nonneg (ha.nonneg x) (density_nonneg p hf hg x)))
    _ = K * J p a g f := integral_const_mul _ _
    _ ≤ K * (ρ^b * J p a g tent) :=
      mul_le_mul_of_nonneg_left (iterate_bound p hp₀ b h₁ h₂ hρ ha hg hrow) hK.le
    _ = _ := by ring

/-- A finite collection of positive spatial rows produces a single depth- and
parameter-independent constant. The set of parameters may be disconnected. -/
theorem family_bound {ι : Type*} [Fintype ι] (p : ℝ) (hp : 0 ≤ p) (S : Set ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (a g : ι → ℝ → ℝ) (ha : ∀ i, Weight (a i)) (hg : ∀ i, Comparable (g i))
    (hc : ∀ z ∈ S, 1 ≤ 3*z ∧ 3*z ≤ 3/2 ∧ ∃ i, Row p (3*z) ρ (a i) (g i))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hmin : ∀ i, ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ x ∈ Icc (-1+ε) (1-ε), a₀ ≤ a i x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ S, ∀ b : ℕ,
      IntegrableOn (fun x => (frozenTail b z x)⁻¹^p) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail b z x)⁻¹^p) ≤ C * ρ^b := by
  classical
  choose low hlow hlow' using hmin
  choose C hC hCs using fun i => interior_bound p hp (ha i) (hg i) (hlow i) hε hε' (hlow' i)
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i), fun z hz b => ?_⟩
  obtain ⟨hl,hu,i,hr⟩ := hc z hz
  have h := hCs i hl hu hρ hr b
  dsimp only at h
  rw [L_iterate_eq_frozenTail b z (by linarith)] at h
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum
    (fun j (_ : j ∈ (Finset.univ : Finset ι)) => hC j) (Finset.mem_univ i)) (pow_nonneg hρ _))⟩

theorem coeff_seventeen_eighth (u : ℝ) (a g : ℝ → ℝ) (x : ℝ) :
    coeff (17/8) u a g x = a x * (g x / L u g x)^(25/8:ℝ) := by
  unfold coeff
  rw [show (17/8+1:ℝ) = 25/8 by norm_num]

theorem seventeenEighthRow_of_pointwise {u ρ : ℝ} {a g : ℝ → ℝ}
    (h : ∀ y ∈ Ioo (-1:ℝ) 1,
      dual u (fun x => a x * (g x / L u g x)^(25/8:ℝ)) y ≤ ρ * a y) :
    Row (17/8) u ρ a g := by
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  exact .of_forall fun y hy => by
    rw [show coeff (17/8) u a g =
      (fun x => a x * (g x / L u g x)^(25/8:ℝ)) from funext (coeff_seventeen_eighth u a g)]
    exact h y hy

/-- The row hypothesis is the dual inequality at exponent 25/8. -/
theorem inverseSeventeenEighthFamily {ι : Type*} [Fintype ι] (S : Set ℝ)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (a g : ι → ℝ → ℝ)
    (ha : ∀ i, Weight (a i)) (hg : ∀ i, Comparable (g i))
    (hc : ∀ z ∈ S, 1 ≤ 3*z ∧ 3*z ≤ 3/2 ∧ ∃ i, Row (17/8) (3*z) ρ (a i) (g i))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hmin : ∀ i, ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ x ∈ Icc (-1+ε) (1-ε), a₀ ≤ a i x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ S, ∀ b : ℕ,
      IntegrableOn (fun x => (frozenTail b z x)⁻¹^(17/8:ℝ)) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail b z x)⁻¹^(17/8:ℝ)) ≤ C * ρ^b :=
  family_bound (17/8) (by norm_num) S ρ hρ a g ha hg hc hε hε' hmin


end Favard.DualSpatialReal
