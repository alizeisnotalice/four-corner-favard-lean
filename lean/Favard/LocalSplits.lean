import Favard.LocalDiagonal
import Favard.Transfer

/-! First unequal digits of a pair of prefixes. Only the two middle
children overlap on a set of positive length in the basic slope band. -/
noncomputable section
open MeasureTheory Set Filter Finset
open scoped NNReal
namespace Favard

def cornerPull (a : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ := g ((y+a)/4)

def cornerMean (t : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  (1/4:ℝ) * ∑ d : Fin 4, cornerPull (transferDigit (normShift t) d) g y

def weightedCorr (k : ℕ) (t c : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ y, g y * (Z k t y * Z k t (y+c))

/-- The two ordered middle collisions after the first unequal digit.
The spatial test follows the first child in the physical coordinate. -/
def middleCollision (k : ℕ) (t : ℝ) (g : ℝ → ℝ) : ℝ :=
  (1/2:ℝ) * weightedCorr k t (3 - normShift t - normShift t) (cornerPull (3-normShift t) g)

theorem cornerPull_lipschitz {K : ℝ≥0} {g : ℝ → ℝ} (h : LipschitzWith K g) (a : ℝ) :
    LipschitzWith (K/4) (cornerPull a g) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  calc
    _ ≤ (K:ℝ)*dist ((x+a)/4) ((y+a)/4) := h.dist_le_mul _ _
    _ = _ := by
      simp only [Real.dist_eq, NNReal.coe_div, NNReal.coe_ofNat]
      rw [show (x+a)/4-(y+a)/4 = (x-y)/4 by ring, abs_div, abs_of_pos (by norm_num : (0:ℝ)<4)]
      ring

theorem cornerMean_bound (t : ℝ) {g : ℝ → ℝ} (h : ∀ x, |g x| ≤ 1) (x : ℝ) :
    |cornerMean t g x| ≤ 1 := by
  unfold cornerMean
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/4)]
  have hs := (Finset.abs_sum_le_sum_abs (fun d : Fin 4 => cornerPull (transferDigit (normShift t) d) g x) univ).trans
    (Finset.sum_le_sum fun d _ => h ((x+transferDigit (normShift t) d)/4))
  norm_num at hs
  linarith

theorem cornerMean_lipschitz (t : ℝ) {K : ℝ≥0} {g : ℝ → ℝ} (h : LipschitzWith K g) :
    LipschitzWith (K/4) (cornerMean t g) := by
  apply LipschitzWith.of_le_add_mul
  intro x y
  have H := Finset.sum_le_sum (s := (univ : Finset (Fin 4))) fun d _ =>
    (cornerPull_lipschitz h (transferDigit (normShift t) d)).le_add_mul x y
  unfold cornerMean
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at H
  linarith only [H]

theorem integral_weighted_affine (f g : ℝ → ℝ) (a : ℝ) :
    (∫ x, g x * f (4*x-a)) = (1/4:ℝ) * ∫ y, cornerPull a g y * f y := by
  let h := fun y => cornerPull a g y * f y
  have he (x : ℝ) : g x * f (4*x-a) = h (4*x-a) := by
    dsimp [h,cornerPull]
    rw [show (4*x-a+a)/4=x by ring]
  simp_rw [he]
  rw [Measure.integral_comp_mul_left (fun y => h (y-a)) 4, integral_sub_right_eq_self]
  norm_num
  rfl

theorem weightedCorr_unit (k : ℕ) (t c : ℝ) :
    weightedCorr k t c (fun _ => 1) = autocorrelation k t c := by
  simp [weightedCorr,autocorrelation]

theorem middleCollision_unit (k : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    middleCollision k t (fun _ => 1) = 2 * energyIncrement k t := by
  rw [energyIncrement_eq_autocorrelation k hl hu]
  change (1/2:ℝ)*weightedCorr k t _ (fun _ => 1) = _
  rw [weightedCorr_unit]
  ring

private theorem middle_square (n : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    ∀ᵐ x : ℝ, Z (n+1) t x ^ 2 =
      (∑ d : Fin 4, Z n t (4*x-transferDigit (normShift t) d)^2) +
      2 * (Z n t (4*x-(3-normShift t))*Z n t (4*x-normShift t)) := by
  have ht : 0 ≤ t := by linarith
  have hp : 0 < 1+t := by linarith
  have h₁ : 1 ≤ normShift t := (le_div_iff₀ hp).mpr (by linarith)
  have h₂ : normShift t ≤ 3/2 := (div_le_iff₀ hp).mpr (by linarith)
  have hleft (y : ℝ) (hy : y < 0) : Z n t y = 0 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) (Z_nonneg _ _ _)
    exact hy.not_ge (Z_pos_subset n ht h).1
  have hright (y : ℝ) (hy : 1 < y) : Z n t y = 0 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) (Z_nonneg _ _ _)
    exact hy.not_ge (Z_pos_subset n ht h).2
  filter_upwards [volume.ae_ne (1/4:ℝ), volume.ae_ne (3/4:ℝ)] with x hx hy
  simp [Z_succ,transferDigit,Fin.sum_univ_succ]
  rcases lt_or_gt_of_ne hx with h | h
  · rw [hleft (4*x-normShift t) (by linarith), hleft (4*x-(3-normShift t)) (by linarith),
      hleft (4*x-3) (by linarith)]
    ring
  rw [hright (4*x) (by linarith)]
  rcases lt_or_gt_of_ne hy with h' | h'
  · rw [hleft (4*x-3) (by linarith)]; ring
  · rw [hright (4*x-normShift t) (by linarith), hright (4*x-(3-normShift t)) (by linarith)]; ring

theorem corr_integrable (n : ℕ) (t c : ℝ) : Integrable (fun y => Z n t y * Z n t (y+c)) := by
  simpa only [sub_neg_eq_add] using
    (integrable_Z n t).mul_bdd ((integrable_Z n t).comp_sub_right (-c)).aestronglyMeasurable
      (c := (4:ℝ)^n) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Z_nonneg _ _ _)]
        exact Z_le_pow _ _ _)

private theorem corr_rebase (x a b : ℝ) : 4*x-b = (4*x-a)+(a-b) := by ring

/-- Exact first-split recursion, valid for signed bounded spatial tests. -/
theorem delayEnergy_middle_succ (n : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1)
    {g : ℝ → ℝ} (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) :
    delayEnergy (n+1) t g = delayEnergy n t (cornerMean t g) + middleCollision n t g := by
  let a := 3-normShift t
  let b := normShift t
  let d := transferDigit b
  let f := fun y => Z n t y * Z n t (y+(a-b))
  have fi : Integrable f := corr_integrable _ _ _
  have hs (v : Fin 4) : Integrable (fun x : ℝ => g x * Z n t (4*x-d v)^2) :=
    (((integrable_Z_sq n t).comp_sub_right _).comp_mul_left' (by norm_num)).bdd_mul
      hg.aestronglyMeasurable (Eventually.of_forall hb)
  have hf : Integrable (fun x : ℝ => (2:ℝ)*(g x * f (4*x-a))) :=
    (((fi.comp_sub_right a).comp_mul_left' (by norm_num)).bdd_mul hg.aestronglyMeasurable
      (Eventually.of_forall hb)).const_mul _
  have he : ∀ᵐ x : ℝ, g x * Z (n+1) t x^2 =
      (∑ v : Fin 4, g x * Z n t (4*x-d v)^2) + 2*(g x * f (4*x-a)) := by
    filter_upwards [middle_square n hl hu] with x hx
    change g x * _ = _ + 2*(g x*(Z n t (4*x-a)*Z n t ((4*x-a)+(a-b))))
    rw [hx, mul_add, Finset.mul_sum, ← corr_rebase x a b]
    ring
  have hi (v : Fin 4) : Integrable (fun y => cornerPull (d v) g y * Z n t y^2) :=
    (integrable_Z_sq n t).bdd_mul
      (hg.comp (show Measurable (fun y : ℝ => (y+d v)/4) by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun y => hb _)
  have hdiag : delayEnergy n t (cornerMean t g) = (1/4:ℝ) *
      ∑ v : Fin 4, ∫ y, cornerPull (d v) g y * Z n t y^2 := by
    unfold delayEnergy cornerMean
    simp_rw [mul_assoc, Finset.sum_mul]
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
  have hdiag' (v : Fin 4) : (∫ x : ℝ, g x * Z n t (4*x-d v)^2) =
      (1/4 : ℝ) * ∫ y, cornerPull (d v) g y * Z n t y^2 :=
    integral_weighted_affine (fun y => Z n t y^2) g _
  unfold delayEnergy
  rw [integral_congr_ae he, integral_add (integrable_finsetSum _ (fun v _ => hs v)) hf,
    integral_finsetSum _ (fun v _ => hs v), integral_const_mul, integral_weighted_affine f g a]
  simp_rw [hdiag']
  rw [← Finset.mul_sum]
  change _ = delayEnergy n t (cornerMean t g) + (1/2:ℝ) * ∫ y, cornerPull a g y * f y
  rw [hdiag]
  ring

theorem cornerMean_iterate_bound (j : ℕ) (t : ℝ) {g : ℝ → ℝ} (hb : ∀ x, |g x| ≤ 1) :
    ∀ x, |((cornerMean t)^[j] g) x| ≤ 1 := by
  induction j with
  | zero => exact hb
  | succ j ih => rw [Function.iterate_succ_apply']; exact cornerMean_bound t ih

theorem cornerMean_iterate_lipschitz (j : ℕ) (t : ℝ) {K : ℝ≥0} {g : ℝ → ℝ} (h : LipschitzWith K g) :
    LipschitzWith (K/(4:ℝ≥0)^j) ((cornerMean t)^[j] g) := by
  induction j with
  | zero => simpa using h
  | succ j ih => rw [Function.iterate_succ_apply', pow_succ, div_mul_eq_div_div]; exact cornerMean_lipschitz t ih

private theorem local_sum_blocks (M d : ℕ) (f : ℕ → ℝ) :
    ∑ a ∈ range (M*d), f a = ∑ q ∈ range d, ∑ i ∈ range M, f (i+M*q) := by
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]; simp [Nat.add_comm (M*d)]

theorem prefixMap_leading (b i : ℕ) (hi : i < 4^b) (v : Fin 4) (t y : ℝ) :
    prefixMap (b+1) (i+4^b*v.val) t y =
      (prefixMap b i t y + transferDigit (normShift t) v)/4 := by
  have hM : 0 < (4:ℕ)^b := by positivity
  have hs : prefixShift v.val t = transferDigit (normShift t) v := by
    fin_cases v <;> rfl
  unfold prefixMap
  rw [prefixStart, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.add_mul_div_left _ _ hM,
    Nat.div_eq_of_lt hi, zero_add, hs]
  rw [pow_succ, div_mul_eq_div_div]
  ring

theorem cornerMean_iterate_eq_prefixes (b : ℕ) (t : ℝ) (g : ℝ → ℝ) (y : ℝ) :
    ((cornerMean t)^[b] g) y = ((4:ℝ)^b)⁻¹ * ∑ i ∈ range (4^b), g (prefixMap b i t y) := by
  induction b generalizing g with
  | zero => simp [prefixMap,prefixStart]
  | succ b ih =>
    rw [Function.iterate_succ_apply, ih, show (4:ℕ)^(b+1) = 4^b*4 from pow_succ _ _, local_sum_blocks,
      ← Fin.sum_univ_eq_sum_range (fun q => ∑ i ∈ range (4^b), g (prefixMap (b+1) (i+4^b*q) t y))]
    simp only [cornerMean]
    rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc, pow_succ, mul_inv]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i hi => ?_
      rw [prefixMap_leading b i (Finset.mem_range.mp hi)]
      rfl

theorem prefixDiagonal_eq_cornerMean (b s : ℕ) (t : ℝ) {g : ℝ → ℝ}
    (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) :
    prefixDiagonal b s t g = delayEnergy s t ((cornerMean t)^[b] g) := by
  have hi (i : ℕ) : Integrable (fun y => g (prefixMap b i t y) * Z s t y^2) :=
    (integrable_Z_sq s t).bdd_mul (hg.comp (measurable_prefixMap _ _ _)).aestronglyMeasurable
      (Eventually.of_forall fun y => hb _)
  unfold delayEnergy prefixDiagonal
  simp_rw [cornerMean_iterate_eq_prefixes, mul_assoc, Finset.sum_mul]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]

/-- The j-th summand enumerates the earliest unequal digit after j common
digits. Its residual first-split suffix has depth s+b-1-j. -/
def splitSum (b s : ℕ) (t : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ j ∈ range b, middleCollision (s+(b-1-j)) t ((cornerMean t)^[j] g)

theorem delayEnergy_earliest_splits (b s : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1)
    {K : ℝ≥0} {g : ℝ → ℝ} (hL : LipschitzWith K g) (hb : ∀ x, |g x| ≤ 1) :
    delayEnergy (s+b) t g = prefixDiagonal b s t g + splitSum b s t g := by
  rw [prefixDiagonal_eq_cornerMean _ _ _ hL.continuous.measurable hb]
  induction b generalizing K g with
  | zero => simp [splitSum]
  | succ b ih =>
    rw [Nat.add_succ, delayEnergy_middle_succ _ hl hu hL.continuous.measurable hb,
      ih (cornerMean_lipschitz t hL) (cornerMean_bound t hb), Function.iterate_succ_apply]
    unfold splitSum
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero, Function.iterate_zero_apply, Function.iterate_succ_apply]
    have hh (j : ℕ) : b-(j+1) = b-1-j := by omega
    have hu' : (∑ j ∈ range b, middleCollision (s+(b-(j+1))) t ((cornerMean t)^[j] (cornerMean t g))) =
        ∑ j ∈ range b, middleCollision (s+(b-1-j)) t ((cornerMean t)^[j] (cornerMean t g)) :=
      Finset.sum_congr rfl fun j _ => by rw [hh j]
    rw [hu']
    ring

theorem prefixOffDiagonal_eq_earliest_splits (b s : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1)
    {K : ℝ≥0} {g : ℝ → ℝ} (hL : LipschitzWith K g) (hb : ∀ x, |g x| ≤ 1) :
    prefixOffDiagonal b s t g = splitSum b s t g := by
  have h := delayEnergy_prefix_decomposition b s t hL.continuous.measurable hb
  linarith only [h,delayEnergy_earliest_splits b s hl hu hL hb]


end Favard
