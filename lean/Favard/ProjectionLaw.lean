import Favard.CopyEnergy
import Favard.Geometry
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.UniformOn

/-! The infinite four-corner digit law and its projected prefix measures. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace Favard

abbrev CornerStream := ℕ → Fin 4

def cornerStreamLaw : Measure CornerStream :=
  Measure.infinitePi (fun _ : ℕ => uniformOn (univ : Set (Fin 4)))

instance : IsProbabilityMeasure cornerStreamLaw := by unfold cornerStreamLaw; infer_instance

private def xDigit (b : Fin 4) : Fin 4 := if 2 ≤ b.val then 3 else 0
private def yDigit (b : Fin 4) : Fin 4 := if b.val % 2 = 1 then 3 else 0

/-- Each iid uniform corner label specifies the horizontal and vertical
base-four digits in {0,3}. -/
def projectionValue (t : ℝ) (ω : CornerStream) : ℝ :=
  (Real.ofDigits (fun n => xDigit (ω n)) + t * Real.ofDigits (fun n => yDigit (ω n))) / (1+t)

private theorem measurable_digitCoord (d : Fin 4 → Fin 4) :
    Measurable (fun ω : CornerStream => Real.ofDigits (fun n => d (ω n))) := by
  unfold Real.ofDigits
  apply Measurable.tsum
  intro n
  unfold Real.ofDigitsTerm
  exact ((measurable_of_countable (f := fun b : Fin 4 => ((d b).val : ℝ))).comp
    (measurable_pi_apply n)).mul_const _

theorem measurable_projectionValue (t : ℝ) : Measurable (projectionValue t) :=
  ((measurable_digitCoord xDigit).add ((measurable_digitCoord yDigit).const_mul t)).div_const _

def projectionLaw (t : ℝ) : Measure ℝ := cornerStreamLaw.map (projectionValue t)

instance (t : ℝ) : IsProbabilityMeasure (projectionLaw t) := by
  unfold projectionLaw
  infer_instance

private theorem digitCoord_succ (d : Fin 4 → Fin 4) (ω : CornerStream) :
    Real.ofDigits (fun n => d (ω n)) =
      (((d (ω 0)).val : ℝ) + Real.ofDigits (fun n => d (ω (n+1)))) / 4 := by
  have hh := Real.ofDigits_eq_sum_add_ofDigits (fun n => d (ω n)) 1
  convert! hh using 1
  norm_num [Real.ofDigitsTerm]
  ring

private theorem projectionValue_succ {t : ℝ} (ht : 0 ≤ t) (ω : CornerStream) :
    projectionValue t ω =
      (prefixShift (ω 0).val t + projectionValue t (fun n => ω (n+1))) / 4 := by
  have hp : 0 < 1+t := by linarith
  have hd (b : Fin 4) : prefixShift b.val t =
      (((xDigit b).val : ℝ) + t * ((yDigit b).val : ℝ)) / (1+t) := by
    fin_cases b <;> norm_num [prefixShift, xDigit, yDigit, normShift] <;> field_simp
    ring
  unfold projectionValue
  rw [digitCoord_succ xDigit ω, digitCoord_succ yDigit ω, hd]
  ring

private theorem digitCoord_mem_cantor (d : Fin 4 → Fin 4)
    (hd : ∀ b, d b = 0 ∨ d b = 3) (ω : CornerStream) (n : ℕ) :
    Real.ofDigits (fun i => d (ω i)) ∈ cantor n := by
  induction n generalizing ω with
  | zero => exact ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩
  | succ n ih =>
    have h := ih (fun i => ω (i+1))
    rw [cantor, digitCoord_succ d ω]
    rcases hd (ω 0) with h0 | h3
    · exact Or.inl ⟨_, h, by simp [h0]⟩
    · exact Or.inr ⟨_, h, by simp [h3, add_comm]⟩

/-- Every coded point belongs to every normalized finite projection. -/
theorem projectionValue_mem {t : ℝ} (ht : 0 ≤ t) (ω : CornerStream) (n : ℕ) :
    (1+t) * projectionValue t ω ∈ projected n 1 t := by
  have hp : 0 < 1+t := by linarith
  refine ⟨(_, _), ⟨digitCoord_mem_cantor xDigit (fun b => by
    unfold xDigit; split <;> simp) ω n, digitCoord_mem_cantor yDigit (fun b => by
    unfold yDigit; split <;> simp) ω n⟩, ?_⟩
  let X := Real.ofDigits (fun i => xDigit (ω i))
  let Y := Real.ofDigits (fun i => yDigit (ω i))
  change 1*X + t*Y = (1+t)*((X+t*Y)/(1+t))
  field_simp

/-- Almost every spatial point simultaneously belongs to all finite normalized projections. -/
theorem projectionLaw_ae_mem {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ x ∂projectionLaw t, ∀ n : ℕ, (1+t) * x ∈ projected n 1 t := by
  apply ae_map_iff (measurable_projectionValue t).aemeasurable ?_ |>.2
  · exact Eventually.of_forall fun ω n => projectionValue_mem ht ω n
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun n => (isCompact_projected n 1 t).measurableSet.preimage
      (measurable_const.mul measurable_id)

private theorem stream_head_tail :
    cornerStreamLaw.map (fun ω => (ω 0, fun n => ω (n+1))) =
      (uniformOn (univ : Set (Fin 4))).prod cornerStreamLaw := by
  let P := fun _ : ℕ => uniformOn (univ : Set (Fin 4))
  have hi : iIndepFun (fun (i : ℕ) (ω : CornerStream) => ω i) cornerStreamLaw :=
    iIndepFun_infinitePi (P := P) (X := fun _ b => b) (fun _ => measurable_id)
  have hi' := hi.indepFun_set ({0} : Set ℕ) (Ioi 0) (by simp)
    (fun i => measurable_pi_apply i)
  have h : IndepFun (fun ω : CornerStream => ω 0) (fun ω n => ω (n+1)) cornerStreamLaw :=
    by
      let u : (({0} : Set ℕ) → Fin 4) → Fin 4 := fun a => a ⟨0, by simp⟩
      let v : (Ioi (0 : ℕ) → Fin 4) → CornerStream := fun a n => a ⟨n+1, by simp⟩
      have hu : Measurable u := measurable_pi_apply _
      have hv : Measurable v := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
      exact hi'.comp hu hv
  rw [h.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    (measurable_pi_iff.mpr fun n => measurable_pi_apply (n+1)).aemeasurable]
  change (Measure.map _ (Measure.infinitePi P)).prod
    (Measure.map _ (Measure.infinitePi P)) = _
  rw [Measure.infinitePi_map_eval, Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective]
  rfl

private theorem projectionLaw_four {t : ℝ} (ht : 0 ≤ t) (s : Set ℝ) (hs : MeasurableSet s) :
    projectionLaw t s = (4:ℝ≥0∞)⁻¹ * ∑ b ∈ Finset.range 4,
      projectionLaw t ((fun y => (prefixShift b t + y)/4) ⁻¹' s) := by
  let branch : Fin 4 × CornerStream → ℝ := fun v => (prefixShift v.1.val t + projectionValue t v.2)/4
  have hb : Measurable branch :=
    (((measurable_of_countable (f := fun b : Fin 4 => prefixShift b.val t)).comp
      measurable_fst).add ((measurable_projectionValue t).comp measurable_snd)).div_const _
  have hsplit : Measurable (fun ω : CornerStream => (ω 0, fun n => ω (n+1))) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun n => measurable_pi_apply (n+1))
  have he : projectionLaw t =
      ((uniformOn (univ : Set (Fin 4))).prod cornerStreamLaw).map branch := by
    rw [← stream_head_tail, Measure.map_map hb hsplit]
    exact congrArg (fun f => cornerStreamLaw.map f) (funext (projectionValue_succ ht))
  nth_rw 1 [he]
  rw [Measure.map_apply hb hs, Measure.prod_apply (hb hs), lintegral_fintype]
  rw [← Fin.sum_univ_eq_sum_range (fun b =>
    projectionLaw t ((fun y => (prefixShift b t + y)/4) ⁻¹' s)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hm : Measurable (fun y : ℝ => (prefixShift b.val t + y)/4) := by fun_prop
  rw [projectionLaw, Measure.map_apply (measurable_projectionValue t) (hm hs),
    uniformOn_univ, Measure.count_singleton, Fintype.card_fin, mul_comm]
  norm_num
  rfl

/-- Physical affine map for a labeled prefix. -/
def prefixMap (j i : ℕ) (t y : ℝ) : ℝ := prefixStart j i t + y / (4:ℝ)^j

theorem measurable_prefixMap (j i : ℕ) (t : ℝ) : Measurable (prefixMap j i t) := by
  unfold prefixMap
  fun_prop

private theorem law_blocks (M d : ℕ) (f : ℕ → ℝ≥0∞) :
    ∑ a ∈ Finset.range (M*d), f a =
      ∑ b ∈ Finset.range d, ∑ i ∈ Finset.range M, f (i + M*b) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    simp only [Nat.add_comm (M*d)]

/-- Exact prefix decomposition of the single infinite law at every depth.
Labels with equal endpoints contribute separately. -/
theorem projectionLaw_prefix_apply (j : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (s : Set ℝ) (hs : MeasurableSet s) :
    projectionLaw t s = (4:ℝ≥0∞)⁻¹^j *
      ∑ i ∈ Finset.range (4^j), projectionLaw t (prefixMap j i t ⁻¹' s) := by
  induction j generalizing s with
  | zero =>
    have hid : prefixMap 0 0 t = id := funext fun x => by simp [prefixMap, prefixStart]
    simp [hid]
  | succ j ih =>
    let M := 4^j
    have hM : 0 < M := by dsimp [M]; positivity
    rw [projectionLaw_four ht s hs, show (4:ℕ)^(j+1) = M*4 from pow_succ _ _, law_blocks,
      pow_succ', mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    let f : ℝ → ℝ := fun y => (prefixShift b t + y)/4
    have hf : Measurable f := by dsimp [f]; fun_prop
    rw [ih (f ⁻¹' s) (hf hs)]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    apply congrArg (projectionLaw t)
    ext y
    change f (prefixMap j i t y) ∈ s ↔ prefixMap (j+1) (i+M*b) t y ∈ s
    suffices hh : f (prefixMap j i t y) = prefixMap (j+1) (i+M*b) t y by rw [hh]
    change (prefixShift b t + (prefixStart j i t + y/(4:ℝ)^j))/4 =
      (prefixStart j ((i+M*b)%M) t + prefixShift ((i+M*b)/M) t)/4 + y/(4:ℝ)^(j+1)
    have hi' := Finset.mem_range.mp hi
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi', Nat.add_mul_div_left _ _ hM,
      Nat.div_eq_of_lt hi', zero_add, pow_succ, div_mul_eq_div_div]
    ring

/-- Measure-valued mixture, so that every summand uses the original law
as the common residual probability. -/
theorem projectionLaw_prefix_mixture (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    projectionLaw t = ((4:ℝ≥0∞)⁻¹^j) •
      ∑ i ∈ Finset.range (4^j), (projectionLaw t).map (prefixMap j i t) := by
  ext s hs
  rw [smul_apply, smul_eq_mul, sum_apply]
  simp_rw [Measure.map_apply (measurable_prefixMap _ _ _) hs]
  exact projectionLaw_prefix_apply j ht s hs

theorem projectionLaw_ae_unit {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ x ∂projectionLaw t, x ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [projectionLaw_ae_mem ht] with x hx
  exact Z_pos_subset 0 ht ((Z_pos_iff 0 ht x).mpr (hx 0))

/-- The two extreme children have disjoint hulls. At most three branches
can carry a given atom at each step, including degenerate slopes. -/
theorem projectionLaw_nullSingletonClass {t : ℝ} (ht : 0 ≤ t) : NullSingletonClass (projectionLaw t) := by
  let μ := projectionLaw t
  have hout {x : ℝ} (hx : x ∉ Icc (0:ℝ) 1) : μ.real {x} = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mpr
    have hnull : μ (Icc (0:ℝ) 1)ᶜ = 0 := (ae_iff.mp (projectionLaw_ae_unit ht))
    exact measure_mono_null (singleton_subset_iff.mpr hx) hnull
  have hf (x : ℝ) : μ.real {x} = (4:ℝ)⁻¹ * ∑ b ∈ Finset.range 4, μ.real {4*x-prefixShift b t} := by
    have he := congrArg ENNReal.toReal (projectionLaw_four ht {x} (measurableSet_singleton _))
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun i hi => measure_ne_top μ _)] at he
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat] at he
    refine he.trans ?_
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    have hs : (fun y : ℝ => (prefixShift b t + y)/4) ⁻¹' ({x} : Set ℝ) = {4*x-prefixShift b t} := by
      ext y
      change (prefixShift b t+y)/4 = x ↔ y = 4*x-prefixShift b t
      constructor <;> intro h <;> linarith
    rw [hs]
    rfl
  have bound (j : ℕ) (x : ℝ) : μ.real {x} ≤ (3/4:ℝ)^j := by
    induction j generalizing x with
    | zero => simp [μ]
    | succ j ih =>
      rw [hf, pow_succ]
      norm_num [Finset.sum_range_succ, prefixShift]
      have ha := ih (4*x - normShift t)
      have hb := ih (4*x - (3-normShift t))
      by_cases hx : 4*x ≤ 1
      · have ho := hout (x := 4*x-3) (fun h => by linarith [h.1])
        linarith [ih (4*x)]
      · have ho := hout (x := 4*x) (fun h => hx h.2)
        linarith [ih (4*x-3)]
  refine ⟨fun x => ?_⟩
  apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
  exact le_antisymm (ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)) (Eventually.of_forall fun j => bound j x))
    measureReal_nonneg

/-- Any measurable set containing whole labeled prefix hulls receives their
full mixture weights, even when some of those hulls coincide. -/
theorem projectionLaw_mass_ge_prefixes (j : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (s : Set ℝ) (hs : MeasurableSet s) (words : Finset ℕ) (hw : words ⊆ Finset.range (4^j))
    (hc : ∀ i ∈ words, Icc (prefixStart j i t)
      (prefixStart j i t + ((4:ℝ)^j)⁻¹) ⊆ s) :
    ((words.card : ℝ) / (4:ℝ)^j) ≤ (projectionLaw t).real s := by
  have hs1 (i : ℕ) (hi : i ∈ words) : projectionLaw t (prefixMap j i t ⁻¹' s) = 1 := by
    apply (mem_ae_iff_prob_eq_one ((measurable_prefixMap j i t) hs)).mp
    filter_upwards [projectionLaw_ae_unit ht] with y hy
    apply hc i hi
    change prefixStart j i t ≤ prefixStart j i t + y/(4:ℝ)^j ∧
      prefixStart j i t + y/(4:ℝ)^j ≤ prefixStart j i t + ((4:ℝ)^j)⁻¹
    exact ⟨le_add_of_nonneg_right (div_nonneg hy.1 (by positivity)), add_le_add_right
      (by simpa only [one_div] using div_le_div_of_nonneg_right hy.2 (by positivity)) _⟩
  have he := congrArg ENNReal.toReal (projectionLaw_prefix_apply j ht s hs)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at he
  change _ ≤ (projectionLaw t s).toReal
  rw [he, inv_pow]
  have hsum : (words.card : ℝ) ≤ ∑ i ∈ Finset.range (4^j),
      (projectionLaw t (prefixMap j i t ⁻¹' s)).toReal := by
    calc
      _ = ∑ i ∈ words, (projectionLaw t (prefixMap j i t ⁻¹' s)).toReal := by
        rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ)) (fun i hi => by rw [hs1 i hi]; simp)]
        simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hw (fun _ _ _ => ENNReal.toReal_nonneg)
  simpa only [div_eq_mul_inv, mul_comm (words.card : ℝ)] using
    mul_le_mul_of_nonneg_left hsum (show 0 ≤ ((4:ℝ)^j)⁻¹ by positivity)

/-- A cutoff identically one on a collection of prefix intervals pays for
their total word weight in the survival term of stopped-energy (3). -/
theorem projectionLaw_integral_ge_prefixes (j : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (g : ℝ → ℝ) (hg : Measurable g) (hi : Integrable g (projectionLaw t))
    (hn : ∀ᵐ x ∂projectionLaw t, 0 ≤ g x) (words : Finset ℕ) (hw : words ⊆ Finset.range (4^j))
    (hc : ∀ i ∈ words, ∀ x ∈ Icc (prefixStart j i t)
      (prefixStart j i t + ((4:ℝ)^j)⁻¹), g x = 1) :
    ((words.card : ℝ) / (4:ℝ)^j) ≤ ∫ x, g x ∂projectionLaw t := by
  let s := g ⁻¹' ({1} : Set ℝ)
  have hs : MeasurableSet s := hg (measurableSet_singleton _)
  refine (projectionLaw_mass_ge_prefixes j ht s hs words hw hc).trans ?_
  rw [← integral_indicator_one hs]
  refine integral_mono_ae ((integrable_const (1:ℝ)).indicator hs) hi ?_
  filter_upwards [hn] with x hx
  by_cases hm : x ∈ s
  · simp only [indicator_of_mem hm, Pi.one_apply, show g x = 1 from hm, le_refl]
  · simpa only [indicator_of_notMem hm] using hx


end Favard
