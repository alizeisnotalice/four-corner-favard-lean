import Favard.InteriorPositive
import Favard.LocalConditional
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-! A positive spatial dual certificate bounds all positive integer negative moments.
Each ordered pair of the four digit labels is counted with its multiplicity. -/

noncomputable section
open MeasureTheory Set Filter
namespace Favard
namespace DualSpatial

abbrev Digit := Fin 4 × Fin 4
def shift (u : ℝ) (d : Digit) := transferDigit u d.1 - transferDigit u d.2
def L (u : ℝ) (f : ℝ → ℝ) (x : ℝ) := transfer u f x / 4

theorem L_eq_sum (u : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    L u f x = (∑ d : Digit, f (4*x+shift u d)) / 4 := by
  simp [L, transfer, shift, Fintype.sum_prod_type, sub_eq_add_neg, add_assoc]

/-- Only comparability and measurability of a row are needed. -/
structure Comparable (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  bounds : ∃ l U : ℝ, 0 < l ∧ 0 < U ∧ ∀ x, l * tent x ≤ f x ∧ f x ≤ U * tent x

theorem Comparable.nonneg {f : ℝ → ℝ} (h : Comparable f) (x : ℝ) : 0 ≤ f x := by
  obtain ⟨l,U,hl,_,h⟩ := h.bounds
  exact (mul_nonneg hl.le (tent_nonneg _)).trans (h x).1

theorem Comparable.zero {f : ℝ → ℝ} (h : Comparable f) {x : ℝ} (hx : tent x = 0) :
    f x = 0 := by
  obtain ⟨l,U,_,_,hb⟩ := h.bounds
  exact le_antisymm (by simpa [hx] using (hb x).2) (h.nonneg x)

theorem Comparable.pos {f : ℝ → ℝ} (h : Comparable f) {x : ℝ} (hx : 0 < tent x) :
    0 < f x := by
  obtain ⟨l,U,hl,_,hb⟩ := h.bounds
  exact (mul_pos hl hx).trans_le (hb x).1

theorem comparable_tent : Comparable tent := by
  refine ⟨?_, 1, 1, by norm_num, by norm_num, by simp⟩
  unfold tent
  fun_prop

theorem measurable_L {f : ℝ → ℝ} (hf : Measurable f) (u : ℝ) : Measurable (L u f) := by
  simp only [funext (L_eq_sum u f)]
  fun_prop

theorem Comparable.next {u : ℝ} (hl : 1 ≤ u) (hu : u ≤ 3/2) {f : ℝ → ℝ}
    (hf : Comparable f) : Comparable (L u f) := by
  obtain ⟨l,U,h₁,h₂,hb⟩ := hf.bounds
  refine ⟨measurable_L hf.meas _, l/3, 16*U, by positivity, by positivity, fun x => ?_⟩
  have a := transfer_monotone u (a := fun y => l*tent y) (b := f) (fun y => (hb y).1) x
  have b := transfer_monotone u (a := f) (b := fun y => U*tent y) (fun y => (hb y).2) x
  rw [transfer_const_mul] at a b
  have c := mul_le_mul_of_nonneg_left (transfer_tent_lower hl hu x) h₁.le
  have d := mul_le_mul_of_nonneg_left (transfer_tent_upper hl hu x) h₂.le
  unfold L
  constructor <;> linarith

def density (p : ℕ) (g f : ℝ → ℝ) (x : ℝ) := g x * (g x / f x)^p

/-- The finite perspective Jensen inequality, including zero digit values. -/
theorem finite_jensen {ι : Type*} [Fintype ι] (p : ℕ) (a b : ι → ℝ)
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
    rw [pow_succ']
    calc
      _ = (b i/B * (a i/b i)) * (a i/b i)^p := by ring
      _ = _ := by rw [hstep]; ring
  have h := (convexOn_pow (𝕜 := ℝ) (p+1)).map_sum_le (t := Finset.univ)
    (w := fun i => b i/B) (p := fun i => a i/b i)
    (fun i _ => div_nonneg (hb i) hB.le)
    (by rw [← Finset.sum_div]; exact div_self hB')
    (fun i _ => div_nonneg (ha i) (hb i))
  simp only [smul_eq_mul, hstep, hpow, ← Finset.sum_div] at h
  have h' := (le_div_iff₀ hB).mp h
  change (∑ i, a i) * ((∑ i, a i)/B)^p ≤ _
  convert h' using 1
  rw [pow_succ]
  field_simp
  dsimp [B]
  ring

theorem density_nonneg (p : ℕ) {f g : ℝ → ℝ} (hf : Comparable f) (hg : Comparable g) (x : ℝ) :
    0 ≤ density p g f x :=
  mul_nonneg (hg.nonneg x) (pow_nonneg (div_nonneg (hg.nonneg x) (hf.nonneg x)) _)

theorem perspective_step (p : ℕ) {u : ℝ} (hl : 1 ≤ u) (hu : u ≤ 3/2)
    {f g : ℝ → ℝ} (hf : Comparable f) (hg : Comparable g) (x : ℝ) :
    density p g (L u f) x ≤
      (g x / L u g x)^(p+1) * ((∑ d : Digit, density p g f (4*x+shift u d))/4) := by
  let A := fun d : Digit => g (4*x+shift u d)
  let B := fun d : Digit => f (4*x+shift u d)
  have ha : ∀ d, 0 ≤ A d := fun d => hg.nonneg _
  have hb : ∀ d, 0 ≤ B d := fun d => hf.nonneg _
  have hr : 0 ≤ g x / L u g x := div_nonneg (hg.nonneg _) ((hg.next hl hu).nonneg _)
  by_cases hx : tent x = 0
  · simp [density, hg.zero hx]
  have htx := lt_of_le_of_ne (tent_nonneg x) (Ne.symm hx)
  have hLg := (hg.next hl hu).pos htx
  have hLf := (hf.next hl hu).pos htx
  have hsB : 0 < ∑ d, B d := by
    rw [L_eq_sum] at hLf
    dsimp [B]; linarith
  have hj := finite_jensen p A B ha hb (by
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
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh (pow_nonneg hr (p+1)))
  rw [density, pow_succ, div_pow, div_pow, div_pow]
  field_simp [hLg.ne', hLf.ne']

/-- A uniform bound for the quotient of two comparable rows, including endpoints. -/
theorem ratio_bounded {g f : ℝ → ℝ} (hg : Comparable g) (hf : Comparable f) :
    ∃ K : ℝ, 0 < K ∧ ∀ x, g x / f x ≤ K := by
  obtain ⟨_,U,_,hU,hg'⟩ := hg.bounds
  obtain ⟨l,_,hl,_,hf'⟩ := hf.bounds
  refine ⟨U/l, div_pos hU hl, fun x => ?_⟩
  by_cases h : tent x = 0
  · simp [hf.zero h, (div_pos hU hl).le]
  have hfx := hf.pos (lt_of_le_of_ne (tent_nonneg _) (Ne.symm h))
  rw [div_le_div_iff₀ hfx hl]
  nlinarith only [mul_le_mul_of_nonneg_right (hg' x).2 hl.le,
    mul_le_mul_of_nonneg_left (hf' x).1 hU.le]

theorem Comparable.integrable {f : ℝ → ℝ} (hf : Comparable f) : Integrable f := by
  have hc : Continuous tent := by unfold tent; fun_prop
  have hcs : HasCompactSupport tent := by
    refine HasCompactSupport.intro (K := Icc (-1:ℝ) 1) isCompact_Icc (fun x hx => ?_)
    have h : 1 ≤ |x| := by
      by_contra! h
      exact hx ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩
    exact max_eq_right (by linarith)
  obtain ⟨_,U,_,_,hb⟩ := hf.bounds
  apply ((hc.integrable_of_hasCompactSupport hcs).const_mul U).mono' hf.meas.aestronglyMeasurable
  exact .of_forall fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hf.nonneg x)] using (hb x).2

theorem integrable_density (p : ℕ) {f g : ℝ → ℝ} (hf : Comparable f) (hg : Comparable g) :
    Integrable (density p g f) := by
  obtain ⟨K,hK,h⟩ := ratio_bounded hg hf
  apply hg.integrable.mul_bdd ((hg.meas.div hf.meas).pow_const p).aestronglyMeasurable (c := K^p)
  refine .of_forall fun x => ?_
  change ‖(g x / f x)^p‖ ≤ K^p
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (div_nonneg (hg.nonneg x) (hf.nonneg x)) p)]
  exact pow_le_pow_left₀ (div_nonneg (hg.nonneg x) (hf.nonneg x)) (h x) p

structure Weight (a : ℝ → ℝ) : Prop where
  meas : Measurable a
  nonneg : ∀ x, 0 ≤ a x
  bounded : ∃ K : ℝ, ∀ x, a x ≤ K

theorem Weight.mul_integrable {a f : ℝ → ℝ} (ha : Weight a) (hf : Integrable f) :
    Integrable (fun x => a x * f x) := by
  obtain ⟨K,h⟩ := ha.bounded
  exact hf.bdd_mul ha.meas.aestronglyMeasurable (.of_forall fun x => by
    simpa [Real.norm_eq_abs, abs_of_nonneg (ha.nonneg x)] using h x)

def coeff (p : ℕ) (u : ℝ) (a g : ℝ → ℝ) (x : ℝ) :=
  a x * (g x / L u g x)^(p+1)

theorem coeff_weight (p : ℕ) {u : ℝ} (hl : 1 ≤ u) (hu : u ≤ 3/2)
    {a g : ℝ → ℝ} (ha : Weight a) (hg : Comparable g) : Weight (coeff p u a g) := by
  obtain ⟨M,hM⟩ := ha.bounded
  obtain ⟨K,_,hK⟩ := ratio_bounded hg (hg.next hl hu)
  have hr x := div_nonneg (hg.nonneg x) ((hg.next hl hu).nonneg x)
  exact ⟨ha.meas.mul ((hg.meas.div (measurable_L hg.meas u)).pow_const _),
    fun x => mul_nonneg (ha.nonneg x) (pow_nonneg (hr x) _),
    M*K^(p+1), fun x => mul_le_mul (hM x) (pow_le_pow_left₀ (hr x) (hK x) _)
      (pow_nonneg (hr x) _) ((ha.nonneg x).trans (hM x))⟩

/-- The Jacobian of each inverse affine branch contributes a second factor of four. -/
theorem adjoint_affine (s : ℝ) (H Q : ℝ → ℝ) :
    (∫ x, H x * Q (4*x+s)) = (1/4:ℝ) * ∫ y, H ((y-s)/4) * Q y := by
  let F := fun y => H ((y-s)/4) * Q y
  have he (x : ℝ) : H x * Q (4*x+s) = F (4*x+s) := by
    dsimp [F]
    rw [show (4*x+s-s)/4 = x by ring]
  simp_rw [he]
  change (∫ x, (fun v => F (v+s)) (4*x)) = _
  rw [Measure.integral_comp_mul_left (fun v => F (v+s)) 4, integral_add_right_eq_self]
  norm_num [F, smul_eq_mul]

def dual (u : ℝ) (H : ℝ → ℝ) (y : ℝ) := (∑ d : Digit, H ((y-shift u d)/4))/16

/-- Transfer–adjoint identity for the normalized digit sum. -/
theorem adjoint (u : ℝ) {H Q : ℝ → ℝ} (hH : Weight H) (hQ : Integrable Q) :
    (∫ x, H x * L u Q x) = ∫ y, dual u H y * Q y := by
  have hforward (d : Digit) : Integrable (fun x => H x * Q (4*x+shift u d)) :=
    hH.mul_integrable ((hQ.comp_add_right (shift u d)).comp_mul_left' (by norm_num : (4:ℝ) ≠ 0))
  have hinverse (d : Digit) : Integrable (fun y => H ((y-shift u d)/4) * Q y) := by
    apply Weight.mul_integrable (a := fun y => H ((y-shift u d)/4)) _ hQ
    obtain ⟨K,hK⟩ := hH.bounded
    exact ⟨hH.meas.comp (by fun_prop), fun y => hH.nonneg _, K, fun y => hK _⟩
  have he (x : ℝ) : H x * L u Q x = (1/4:ℝ) * ∑ d : Digit, H x * Q (4*x+shift u d) := by
    rw [L_eq_sum, ← Finset.mul_sum]; ring
  have he' (y : ℝ) : dual u H y * Q y = (1/16:ℝ) * ∑ d : Digit, H ((y-shift u d)/4) * Q y := by
    rw [dual, ← Finset.sum_mul]; ring
  simp_rw [he, he']
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ (fun d _ => hforward d),
    integral_finsetSum _ (fun d _ => hinverse d)]
  simp_rw [adjoint_affine]
  rw [← Finset.mul_sum]
  ring

theorem Weight.dual_weight {H : ℝ → ℝ} (hH : Weight H) (u : ℝ) : Weight (dual u H) := by
  obtain ⟨M,hM⟩ := hH.bounded
  refine ⟨?_, ?_, M, ?_⟩
  · unfold dual
    have hm := hH.meas; fun_prop
  · intro x
    exact div_nonneg (Finset.sum_nonneg fun d _ => hH.nonneg _) (by norm_num)
  · intro x
    unfold dual
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 16)]
    calc
      _ ≤ ∑ _d : Digit, M := Finset.sum_le_sum fun _ _ => hM _
      _ = _ := by norm_num [Fintype.card_prod]; ring

def J (p : ℕ) (a g f : ℝ → ℝ) := ∫ x, a x * density p g f x

/-- The paper's dual inequality is required only almost everywhere in the open support. -/
def Row (p : ℕ) (u ρ : ℝ) (a g : ℝ → ℝ) : Prop :=
  ∀ᵐ y ∂volume.restrict (Ioo (-1:ℝ) 1), dual u (coeff p u a g) y ≤ ρ * a y

theorem contraction (p : ℕ) {u ρ : ℝ} (hl : 1 ≤ u) (hu : u ≤ 3/2) {a f g : ℝ → ℝ}
    (ha : Weight a) (hf : Comparable f) (hg : Comparable g) (hrow : Row p u ρ a g) :
    J p a g (L u f) ≤ ρ * J p a g f := by
  let H := coeff p u a g
  let Q := density p g f
  have hH : Weight H := coeff_weight p hl hu ha hg
  have hQ : Integrable Q := integrable_density p hf hg
  have hiL : Integrable (L u Q) := by
    have hi d := (hQ.comp_add_right (shift u d)).comp_mul_left' (by norm_num : (4:ℝ) ≠ 0)
    simp only [funext (L_eq_sum u Q)]
    exact (integrable_finsetSum _ fun d _ => hi d).div_const _
  have hr := (ae_restrict_iff' measurableSet_Ioo).mp hrow
  calc
    _ ≤ ∫ x, H x * L u Q x := by
      apply integral_mono (ha.mul_integrable (integrable_density p (hf.next hl hu) hg))
        (hH.mul_integrable hiL)
      intro x
      have h := mul_le_mul_of_nonneg_left (perspective_step p hl hu hf hg x) (ha.nonneg x)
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

theorem comparable_iterate (b : ℕ) {u : ℝ} (hl : 1 ≤ u) (hu : u ≤ 3/2) :
    Comparable (((L u)^[b]) tent) := by
  induction b with
  | zero => exact comparable_tent
  | succ b ih => rw [Function.iterate_succ_apply']; exact ih.next hl hu

theorem iterate_bound (p b : ℕ) {u ρ : ℝ} (hl : 1 ≤ u) (hu : u ≤ 3/2) (hρ : 0 ≤ ρ)
    {a g : ℝ → ℝ} (ha : Weight a) (hg : Comparable g) (hrow : Row p u ρ a g) :
    J p a g (((L u)^[b]) tent) ≤ ρ^b * J p a g tent := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (contraction p hl hu ha (comparable_iterate b hl hu) hg hrow).trans
      (mul_le_mul_of_nonneg_left ih hρ)


theorem L_iterate_eq_transfer (u : ℝ) (b : ℕ) (f : ℝ → ℝ) :
    ((L u)^[b]) f = fun x => kernelScale b * (((transfer u)^[b]) f) x := by
  induction b with
  | zero => simp [kernelScale]
  | succ b ih =>
    funext x
    rw [Function.iterate_succ_apply', ih, L, transfer_const_mul, Function.iterate_succ_apply',
      kernelScale_succ]
    ring

theorem L_iterate_eq_frozenTail (b : ℕ) (z : ℝ) (hz : z < 1) :
    ((L (3*z))^[b]) tent = frozenTail b z := by
  let t := z/(1-z)
  have ht : 1+t ≠ 0 := by dsimp [t]; field_simp [sub_ne_zero.mpr hz.ne']; linarith
  have he : t/(1+t) = z := by dsimp [t]; field_simp [sub_ne_zero.mpr hz.ne']; ring
  have hd : normShift t = 3*z := by rw [← he, normShift, mul_div_assoc]
  funext x
  rw [L_iterate_eq_transfer, ← hd]
  change (1/4 : ℝ)^b * _ = _
  rw [← autocorrelation_eq_transfer, autocorrelation_eq_frozenTail, he]

/-- A single row has one compact-interior constant simultaneously at every admissible
parameter, at all depths. The integrability assertion prevents vacuous Bochner bounds. -/
theorem interior_bound (p : ℕ) {a g : ℝ → ℝ} (ha : Weight a) (hg : Comparable g)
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
  have hi := ha.mul_integrable (integrable_density p hf hg)
  have hp (x : ℝ) (hx : x ∈ S) : (f x)⁻¹^p ≤ K * (a x * density p g f x) := by
    have hab : |x| ≤ 1-ε := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    have hgx : l*ε ≤ g x := (mul_le_mul_of_nonneg_left
      (show ε ≤ tent x by exact le_trans (by linarith) (le_max_left _ _)) hl.le).trans (hg' x).1
    have hw : a₀*(l*ε)^(p+1) ≤ a x*(g x)^(p+1) :=
      mul_le_mul (hmin x hx) (pow_le_pow_left₀ (by positivity) hgx _)
        (by positivity) (ha.nonneg x)
    have hw' : 1 ≤ K * (a x*(g x)^(p+1)) := by
      dsimp [K]
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < a₀*(l*ε)^(p+1)), one_mul]
      exact hw
    have heq : K * (a x * density p g f x) = (K * (a x*(g x)^(p+1))) * ((f x)⁻¹^p) := by
      simp only [density, div_eq_mul_inv, mul_pow, pow_succ]; ring
    rw [heq]
    simpa using mul_le_mul_of_nonneg_right hw' (pow_nonneg (inv_nonneg.mpr (hf.nonneg x)) p)
  have hit : IntegrableOn (fun x => (f x)⁻¹^p) S := by
    apply ((hi.const_mul K).integrableOn (s := S)).mono' (hf.meas.inv.pow_const p).aestronglyMeasurable
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    exact .of_forall fun x hx => by
      change ‖(f x)⁻¹^p‖ ≤ K * (a x * density p g f x)
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (hf.nonneg x)) p)]
      exact hp x hx
  refine ⟨hit, ?_⟩
  calc
    _ ≤ ∫ x in S, K * (a x * density p g f x) :=
      setIntegral_mono_on hit (hi.const_mul K).integrableOn measurableSet_Icc hp
    _ ≤ ∫ x, K * (a x * density p g f x) := setIntegral_le_integral (hi.const_mul K)
      (.of_forall fun x => mul_nonneg hK.le (mul_nonneg (ha.nonneg x) (density_nonneg p hf hg x)))
    _ = K * J p a g f := integral_const_mul _ _
    _ ≤ K * (ρ^b * J p a g tent) :=
      mul_le_mul_of_nonneg_left (iterate_bound p b h₁ h₂ hρ ha hg hrow) hK.le
    _ = _ := by ring

/-- The inverse-branch operator written with the nine symmetric digit shifts and
their integer multiplicities, precisely as in the row certificate. -/
theorem dual_eq_weighted (u : ℝ) (H : ℝ → ℝ) (y : ℝ) :
    dual u H y = (∑ i : Fin 3, ∑ j : Fin 3,
      (2 - |transferStep i|) * (2 - |transferStep j|) *
      H ((y - (transferStep i*u + transferStep j*(3-u)))/4)) / 16 := by
  have he : (∑ d : Digit, H ((y-shift u d)/4)) =
      transfer u (fun v => H (-v/4)) (-y/4) := by
    simp only [transfer, Fintype.sum_prod_type, shift]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ring
  rw [dual, he, transfer_eq_weighted]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 2
  ring

/-- A finite collection of positive spatial rows produces a single depth- and
parameter-independent constant. The set of parameters may be disconnected. -/
theorem family_bound {ι : Type*} [Fintype ι] (p : ℕ) (S : Set ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (a g : ι → ℝ → ℝ) (ha : ∀ i, Weight (a i)) (hg : ∀ i, Comparable (g i))
    (hc : ∀ z ∈ S, 1 ≤ 3*z ∧ 3*z ≤ 3/2 ∧ ∃ i, Row p (3*z) ρ (a i) (g i))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hmin : ∀ i, ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ x ∈ Icc (-1+ε) (1-ε), a₀ ≤ a i x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ S, ∀ b : ℕ,
      IntegrableOn (fun x => (frozenTail b z x)⁻¹^p) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail b z x)⁻¹^p) ≤ C * ρ^b := by
  classical
  choose low hlow hlow' using hmin
  choose C hC hCs using fun i => interior_bound p (ha i) (hg i) (hlow i) hε hε' (hlow' i)
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i), fun z hz b => ?_⟩
  obtain ⟨hl,hu,i,hr⟩ := hc z hz
  have h := hCs i hl hu hρ hr b
  dsimp only at h
  rw [L_iterate_eq_frozenTail b z (by linarith)] at h
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum
    (fun j (_ : j ∈ (Finset.univ : Finset ι)) => hC j) (Finset.mem_univ i)) (pow_nonneg hρ _))⟩

theorem transferProfile_eq_frozenTail (b : ℕ) {z : ℝ} (hz : z < 1) :
    (fun x => kernelScale b * (((transfer (3*z))^[b]) tent) x) = frozenTail b z :=
  (L_iterate_eq_transfer _ _ _).symm.trans (L_iterate_eq_frozenTail b z hz)

end DualSpatial
end Favard
