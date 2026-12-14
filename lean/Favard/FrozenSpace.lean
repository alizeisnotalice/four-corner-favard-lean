import Favard.RatioWindow
import Favard.KernelWeak
import Favard.TentTransform
import Favard.TentBound

/-! Exact finite tail kernels and the cost of freezing the angular parameter. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

/-- Both signs are positive because the second coordinate of `kernelAverage`
uses the reflected prefix `kernelB = 3 - differencePrefix`. -/
def frozenTail (l : ℕ) (z u : ℝ) : ℝ :=
  (kernelScale l)^2 * ∑ v : DifferenceWord l, ∑ w : DifferenceWord l,
    scaledTent ((4 : ℝ)^l) (u + (1-z)*differencePrefix v + z*differencePrefix w)

private def tentInterval (T d c : ℝ) : Set ℝ := Icc ((-1/T-c)/d) ((1/T-c)/d)

private theorem mem_tentInterval {T d c u : ℝ} (hd : 0 < d) :
    u ∈ tentInterval T d c ↔ |d*u+c| ≤ 1/T := by
  rw [tentInterval, Set.mem_Icc, div_le_iff₀ hd, le_div_iff₀ hd, abs_le]
  simp only [neg_div, mul_comm d u]; constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

private theorem scaledTent_off {T d c u : ℝ} (hT : 0 < T) (hd : 0 < d)
    (hu : u ∉ tentInterval T d c) : scaledTent T (d*u+c) = 0 := by
  have h := (lt_of_not_ge (fun h => hu ((mem_tentInterval hd).mpr h))).le
  have hx : 1 ≤ |T*(d*u+c)| := by
    rw [abs_mul, abs_of_pos hT, mul_comm]
    exact (div_le_iff₀ hT).mp h
  unfold scaledTent tent; rw [max_eq_right (sub_nonpos.mpr hx), mul_zero]

private theorem tentInterval_integral {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (c M : ℝ) :
    (∫ u : ℝ, (tentInterval T d c).indicator (fun _ => M) u) = 2/T/d*M := by
  rw [tentInterval, integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc,
    smul_eq_mul, show (1/T-c)/d-(-1/T-c)/d = 2/T/d by ring,
    max_eq_left (by positivity)]

private theorem tentInterval_integrable (T d c M : ℝ) :
    Integrable ((tentInterval T d c).indicator (fun _ => M)) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)

private theorem tentInterval_abs_le_four {T d c u : ℝ}
    (hT : 1 ≤ T) (hd : 1/2 ≤ d) (hc : |c| ≤ 1) (hu : u ∈ tentInterval T d c) : |u| ≤ 4 := by
  have hd' : 0 < d := by linarith
  have hs := (mem_tentInterval hd').mp hu
  have hr : 1/T ≤ 1 := (div_le_iff₀ (by linarith : 0 < T)).mpr (by linarith)
  have hh : |d*u| ≤ 2 := calc
    _ = |(d*u+c)-c| := by ring_nf
    _ ≤ |d*u+c| + |c| := abs_sub _ _
    _ ≤ 2 := by linarith
  rw [abs_mul, abs_of_pos hd'] at hh
  nlinarith [mul_le_mul_of_nonneg_right hd (abs_nonneg u)]

/-- The integrated dilation error of a translated normalized tent. -/
theorem scaledTent_dilation_L1 {T θ c : ℝ} (hT : 1 ≤ T) (hθ : |θ| ≤ 1/2) (hc : |c| ≤ 1) :
    (∫ u : ℝ, |scaledTent T ((1+θ)*u+c) - scaledTent T (u+c)|) ≤ 24*|θ| *T := by
  let d := 1+θ
  have hd : 1/2 ≤ d := by dsimp [d]; linarith [(abs_le.mp hθ).1]
  have hd' : 0 < d := by linarith
  have hT' : 0 < T := by linarith
  let M := 4*T^2*|θ|
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let box (e : ℝ) := (tentInterval T e c).indicator (fun _ => M)
  have hbox (e u : ℝ) : 0 ≤ box e u := indicator_nonneg (fun _ _ => hM) u
  have hbound (u : ℝ) (hu : |u| ≤ 4) :
      |scaledTent T (d*u+c) - scaledTent T (u+c)| ≤ M := by
    rw [scaledTent, scaledTent, ← mul_sub, abs_mul, abs_of_pos hT']
    have hl := tent_lipschitz (T*(d*u+c)) (T*(u+c))
    rw [show T*(d*u+c)-T*(u+c) = T*θ*u by dsimp [d]; ring, abs_mul, abs_mul, abs_of_pos hT'] at hl
    calc
      _ ≤ T*((T*|θ|)*|u|) := mul_le_mul_of_nonneg_left hl hT'.le
      _ ≤ T*((T*|θ|)*4) := by gcongr
      _ = M := by dsimp [M]; ring
  have hpt (u : ℝ) : |scaledTent T (d*u+c) - scaledTent T (u+c)| ≤ box d u + box 1 u := by
    by_cases h₁ : u ∈ tentInterval T d c
    · rw [show box d u = M from indicator_of_mem h₁ _]
      linarith [hbound u (tentInterval_abs_le_four hT hd hc h₁), hbox 1 u]
    by_cases h₂ : u ∈ tentInterval T 1 c
    · rw [show box 1 u = M from indicator_of_mem h₂ _]
      linarith [hbound u (tentInterval_abs_le_four hT (by norm_num) hc h₂), hbox d u]
    · rw [scaledTent_off hT' hd' h₁, show u+c = 1*u+c by ring,
        scaledTent_off hT' (by norm_num) h₂, sub_zero, abs_zero]
      exact add_nonneg (hbox d u) (hbox 1 u)
  have hi (e : ℝ) : Integrable (box e) := tentInterval_integrable _ _ _ _
  have h := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun u : ℝ =>
    abs_nonneg (scaledTent T (d*u+c) - scaledTent T (u+c)))) ((hi d).add (hi 1))
    (Filter.Eventually.of_forall hpt)
  change (∫ u, |scaledTent T (d*u+c) - scaledTent T (u+c)|) ≤ ∫ u, box d u + box 1 u at h
  rw [integral_add (hi d) (hi 1)] at h
  simp only [box, tentInterval_integral hT' hd', tentInterval_integral hT' (by norm_num : (0:ℝ)<1), div_one] at h
  apply h.trans
  have hh : 2/T/d ≤ 4/T := (div_le_iff₀ hd').mpr (by
    calc
      _ = (4/T)*(1/2) := by ring
      _ ≤ (4/T)*d := by gcongr)
  calc
    _ ≤ (4/T)*M + (2/T)*M := by gcongr
    _ = _ := by dsimp [M]; field_simp; ring

private theorem integrable_scaledTent_affine {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (c : ℝ) :
    Integrable (fun u : ℝ => scaledTent T (d*u+c)) := by
  have hcont : Continuous (fun u : ℝ => scaledTent T (d*u+c)) := by
    unfold scaledTent tent
    fun_prop
  apply hcont.integrable_of_hasCompactSupport
  exact HasCompactSupport.intro isCompact_Icc (fun u hu => scaledTent_off hT hd hu)

private theorem integral_wordPair_abs_le_sum (m : ℕ) (f : DifferenceWord m → DifferenceWord m → ℝ → ℝ)
    (hf : ∀ v w, Integrable (fun x => |f v w x|)) :
    (∫ x, |(kernelScale m)^2 * ∑ v, ∑ w, f v w x|) ≤
      (kernelScale m)^2 * ∑ v, ∑ w, ∫ x, |f v w x| := by
  let p := (kernelScale m)^2
  have hp : 0 ≤ p := sq_nonneg _
  have hpt (x : ℝ) : |p * ∑ v, ∑ w, f v w x| ≤ p * ∑ v, ∑ w, |f v w x| := by
    rw [abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun v _ => Finset.abs_sum_le_sum_abs _ _)) hp
  have hi v := integrable_finsetSum univ (fun w _ => hf v w)
  have h := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x : ℝ =>
    abs_nonneg (p * ∑ v, ∑ w, f v w x))) ((integrable_finsetSum univ (fun v _ => hi v)).const_mul p)
    (Filter.Eventually.of_forall hpt)
  change _ ≤ ∫ x, p * ∑ v, ∑ w, |f v w x| at h
  rw [integral_const_mul, integral_finsetSum _ (fun v _ => hi v)] at h
  simp_rw [integral_finsetSum _ (fun w _ => hf _ w)] at h
  exact h

private theorem integral_wordPair_abs_le (m : ℕ) (f : DifferenceWord m → DifferenceWord m → ℝ → ℝ)
    {C : ℝ} (hf : ∀ v w, Integrable (fun x => |f v w x|))
    (hb : ∀ v w, (∫ x, |f v w x|) ≤ C) :
    (∫ x, |(kernelScale m)^2 * ∑ v, ∑ w, f v w x|) ≤ C := by
  let p := (kernelScale m)^2
  have hp : 0 ≤ p := sq_nonneg _
  have h := integral_wordPair_abs_le_sum m f hf
  apply h.trans
  calc
    _ ≤ p * ∑ _ : DifferenceWord m, ∑ _ : DifferenceWord m, C :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => sum_le_sum fun w _ => hb v w) hp
    _ = (p * (∑ _ : DifferenceWord m, ∑ _ : DifferenceWord m, (1 : ℝ))) * C := by
      rw [mul_assoc]; simp only [sum_mul, one_mul]
    _ = C := by change kernelAverage m (fun _ _ => 1) * C = C; rw [kernelAverage_one, one_mul]

private theorem abs_differencePrefix_le_one {l : ℕ} (v : DifferenceWord l) : |differencePrefix v| ≤ 1 := by
  have h := differencePrefix_bounds v
  exact abs_le.mpr ⟨by linarith [h.1, kernelScale_pos l], by linarith [h.2, kernelScale_pos l]⟩

/-- Freeze the angular coefficients at one parent in the rescaled spatial variable. -/
private theorem frozenTail_freeze_parent_aux (l : ℕ) {δ q z₀ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hq : 4 ≤ q) (hz₀ : z₀ ∈ Set.Icc 0 1) :
    Integrable (fun u : ℝ => frozenTail l (z₀-δ*u/q) u - frozenTail l z₀ u) ∧
    (∫ u : ℝ, |frozenTail l (z₀-δ*u/q) u - frozenTail l z₀ u|) ≤ 12*δ*(4:ℝ)^l := by
  let T := (4:ℝ)^l
  have hT : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hT' : 0 < T := by linarith
  let θ (v w : DifferenceWord l) := δ*(differencePrefix v-differencePrefix w)/q
  let c (v w : DifferenceWord l) := (1-z₀)*differencePrefix v + z₀*differencePrefix w
  let f (v w : DifferenceWord l) (u : ℝ) :=
    scaledTent T ((1+θ v w)*u+c v w) - scaledTent T (u+c v w)
  have hq' : 0 < q := by linarith
  have hθ (v w) : |θ v w| ≤ δ/2 := by
    have hn := (abs_sub (differencePrefix v) (differencePrefix w)).trans
      (add_le_add (abs_differencePrefix_le_one v) (abs_differencePrefix_le_one w))
    dsimp only [θ]
    rw [abs_div, abs_mul, abs_of_nonneg hδ, abs_of_pos hq', div_le_iff₀ hq']
    calc
      _ ≤ δ*(1+1) := by gcongr
      _ = δ/2*4 := by ring
      _ ≤ δ/2*q := by gcongr
  have hc (v w) : |c v w| ≤ 1 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hz₀.2), abs_of_nonneg hz₀.1]
    calc
      _ ≤ (1-z₀)*1+z₀*1 := add_le_add
        (mul_le_mul_of_nonneg_left (abs_differencePrefix_le_one v) (sub_nonneg.mpr hz₀.2))
        (mul_le_mul_of_nonneg_left (abs_differencePrefix_le_one w) hz₀.1)
      _ = 1 := by ring
  have hd (v w) : 0 < 1+θ v w := by linarith [(abs_le.mp (hθ v w)).1]
  have he (u : ℝ) : frozenTail l (z₀-δ*u/q) u - frozenTail l z₀ u =
      (kernelScale l)^2 * ∑ v, ∑ w, f v w u := by
    unfold frozenTail
    simp only [← mul_sub, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro w _
    dsimp only [f, θ, c, T]
    congr 2 <;> ring
  have hi (v w) : Integrable (f v w) := by
    have h₁ := integrable_scaledTent_affine hT' (hd v w) (c v w)
    have h₂ := integrable_scaledTent_affine hT' (by norm_num : (0:ℝ)<1) (c v w)
    simpa only [one_mul, f] using h₁.sub' h₂
  simp_rw [he]
  constructor
  · exact (integrable_finsetSum _ (fun v _ => integrable_finsetSum _ (fun w _ => hi v w))).const_mul _
  apply integral_wordPair_abs_le
  · intro v w
    exact (hi v w).abs
  · intro v w
    apply (scaledTent_dilation_L1 hT (le_trans (hθ v w) (by linarith)) (hc v w)).trans
    calc
      _ ≤ 24*(δ/2)*T := by gcongr; exact hθ v w
      _ = _ := by ring

/-- Whole-line spatial freezing error for an arbitrary parent. -/
theorem frozenTail_freeze_parent (l : ℕ) {δ q z₀ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hq : 4 ≤ q) (hz₀ : z₀ ∈ Set.Icc 0 1) :
    (∫ u : ℝ, |frozenTail l (z₀-δ*u/q) u - frozenTail l z₀ u|) ≤ 12*δ*(4:ℝ)^l :=
  (frozenTail_freeze_parent_aux l hδ hδ' hq hz₀).2

private def rawMean (k : ℕ) (g : ℝ → ℝ) : ℝ :=
  kernelScale k * ∑ v : DifferenceWord k, g (differencePrefix v)

private theorem rawMean_split (m l : ℕ) (f : ℝ → ℝ) :
    rawMean (m+l) f = rawMean m (fun x => rawMean l (fun v => f (x+kernelScale m*v))) := by
  rw [rawMean, differencePrefix_prefix_average]
  let g (x : ℝ) := rawMean l (fun v => f (x+kernelScale m*v))
  change (∑ w, diffPrefixWeight m w * g (diffPrefixCenter m w)) = rawMean m g
  symm
  have h := differencePrefix_prefix_average m 0 g
  simpa [rawMean, differencePrefix, kernelScale] using h

private theorem rawMean_comm (m l : ℕ) (f : ℝ → ℝ → ℝ) :
    rawMean m (fun x => rawMean l (fun y => f x y)) =
    rawMean l (fun y => rawMean m (fun x => f x y)) := by
  simp only [rawMean, ← mul_sum]
  rw [← mul_assoc, ← mul_assoc, mul_comm (kernelScale m), Finset.sum_comm]

private theorem rawMean_pair (m : ℕ) (f : ℝ → ℝ → ℝ) :
    rawMean m (fun x => rawMean m (fun y => f x y)) =
      (kernelScale m)^2 * ∑ v : DifferenceWord m, ∑ w : DifferenceWord m,
        f (differencePrefix v) (differencePrefix w) := by
  simp only [rawMean, ← mul_sum, pow_two, mul_assoc]

private theorem kernelAverage_split (m l : ℕ) (f : ℝ → ℝ → ℝ) :
    kernelAverage (m+l) f = kernelAverage m (fun a b =>
      rawMean l (fun v => rawMean l (fun w =>
        f (a+kernelScale m*v) (b-kernelScale m*w)))) := by
  change (kernelScale (m+l))^2 * _ = (kernelScale m)^2 * _
  simp only [kernelA, kernelB]
  rw [← rawMean_pair (m+l) (fun x y => f (3+x) (3-y)),
    ← rawMean_pair m (fun x y => rawMean l (fun v => rawMean l (fun w =>
      f ((3+x)+kernelScale m*v) ((3-y)-kernelScale m*w))))]
  rw [rawMean_split m l]
  congr 1
  funext x
  simp_rw [rawMean_split m l]
  rw [rawMean_comm l m]
  congr 1
  funext y
  congr 1
  funext v
  congr 1
  funext w
  congr 1 <;> ring

private theorem rawMean_const_mul (m : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    rawMean m (fun x => c*f x) = c*rawMean m f := by
  simp only [rawMean, ← mul_sum]
  ring

private theorem kernelAverage_const_mul (m : ℕ) (c : ℝ) (f : ℝ → ℝ → ℝ) :
    kernelAverage m (fun a b => c*f a b) = c*kernelAverage m f := by
  simp only [kernelAverage, ← mul_sum]
  ring

/-- Exact conditional decomposition at depth `m`, with all parent and tail weights. -/
theorem triangleKernel_frozenTail_split (m l : ℕ) (z : ℝ) :
    triangleKernel (m+l) z = (1/(4*kernelScale m)) * kernelAverage m (fun a b =>
      frozenTail l z ((a-(a+b)*z)/kernelScale m)) := by
  let r := kernelScale m
  let T := (4:ℝ)^l
  have hr : r ≠ 0 := (kernelScale_pos m).ne'
  have hT : T ≠ 0 := by dsimp [T]; positivity
  have hscale : kernelScale (m+l) = r/T := by
    simp [r,T,kernelScale,pow_add,div_eq_mul_inv]
  let G (a b v w : ℝ) := tent (T*((a-(a+b)*z)/r+(1-z)*v+z*w))
  have harg (a b v w : ℝ) :
      tent (((a+r*v)-((a+r*v)+(b-r*w))*z)/kernelScale (m+l)) = G a b v w := by
    rw [hscale]
    unfold G
    congr 1; field_simp; ring
  have hf (a b : ℝ) : frozenTail l z ((a-(a+b)*z)/r) =
      T*rawMean l (fun v => rawMean l (fun w => G a b v w)) := by
    rw [← rawMean_const_mul]
    simp_rw [← rawMean_const_mul]
    rw [rawMean_pair]
    rfl
  rw [triangleKernel, kernelAverage_split]
  change 1/(4*kernelScale (m+l)) * kernelAverage m (fun a b => rawMean l (fun v =>
      rawMean l (fun w => tent (((a+r*v)-((a+r*v)+(b-r*w))*z)/kernelScale (m+l))))) =
      1/(4*r)*kernelAverage m (fun a b => frozenTail l z ((a-(a+b)*z)/r))
  simp_rw [harg, hf]
  rw [kernelAverage_const_mul, hscale]
  field_simp

/-- Change from the angular coordinate to the spatial coordinate in one parent. -/
theorem integral_parent_pullback (F : ℝ → ℝ) (a : ℝ) {q r : ℝ}
    (hq : 0 < q) (hr : 0 < r) :
    (∫ z : ℝ, (1/(4*r))*F ((a-q*z)/r)) = (1/(4*q))*(∫ u, F u) := by
  have he (z : ℝ) : (a-q*z)/r = -(q/r)*z - -(a/r) := by ring
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => F (x - -(a/r))),
    integral_sub_right_eq_self, smul_eq_mul, abs_inv, abs_neg, abs_of_pos (div_pos hq hr), inv_div]
  field_simp

theorem integrable_parent_pullback {F : ℝ → ℝ} (hF : Integrable F) (a : ℝ) {q r : ℝ}
    (hq : 0 < q) (hr : 0 < r) :
    Integrable (fun z : ℝ => (1/(4*r))*F ((a-q*z)/r)) := by
  have he (z : ℝ) : (a-q*z)/r = -(q/r)*z - -(a/r) := by ring
  simp_rw [he]
  exact ((hF.comp_sub_right (-(a/r))).comp_mul_left' (neg_ne_zero.mpr
    (div_ne_zero hq.ne' hr.ne'))).const_mul _

/-- Angular kernel with all tail coefficients frozen at the corresponding parent ratios. -/
def parentFrozenKernel (m l : ℕ) (z : ℝ) : ℝ :=
  (1/(4*kernelScale m))*kernelAverage m (fun a b =>
    frozenTail l (a/(a+b)) ((a-(a+b)*z)/kernelScale m))

/-- Freezing the full angular kernel at the actual depth-`m` prefixes. -/
theorem triangleKernel_parentFrozen_L1 (m l : ℕ) :
    (∫ z : ℝ, |triangleKernel (m+l) z - parentFrozenKernel m l z|) ≤
      (3/4 : ℝ)*kernelScale m*(4:ℝ)^l := by
  let r := kernelScale m
  have hr : 0 < r := kernelScale_pos m
  have hr' : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let D (a b z : ℝ) := (1/(4*r)) * (frozenTail l z ((a-(a+b)*z)/r) -
    frozenTail l (a/(a+b)) ((a-(a+b)*z)/r))
  have he (z : ℝ) : triangleKernel (m+l) z - parentFrozenKernel m l z =
      (kernelScale m)^2 * ∑ v : DifferenceWord m, ∑ w : DifferenceWord m, D (kernelA v) (kernelB w) z := by
    rw [triangleKernel_frozenTail_split, parentFrozenKernel, ← mul_sub]
    simp only [kernelAverage, D, r, ← mul_sub, ← sum_sub_distrib, ← mul_sum]
    ring
  simp_rw [he]
  have hD (v w : DifferenceWord m) : Integrable (fun z => |D (kernelA v) (kernelB w) z|) ∧
      (∫ z, |D (kernelA v) (kernelB w) z|) ≤ (3/4:ℝ)*r*(4:ℝ)^l := by
    let a := kernelA v
    let b := kernelB w
    let q := a+b
    have ha : 2+r ≤ a := (kernelA_mem_Icc _).1
    have hb : 2+r ≤ b := (kernelB_mem_Icc _).1
    have hq : 4 ≤ q := by dsimp only [q]; linarith
    have hq' : 0 < q := by linarith
    have hz : a/q ∈ Set.Icc 0 1 := ⟨div_nonneg (by linarith) hq'.le,
      (div_le_iff₀ hq').mpr (by dsimp only [q]; linarith)⟩
    let F (u : ℝ) := |frozenTail l (a/q-r*u/q) u - frozenTail l (a/q) u|
    have hd := frozenTail_freeze_parent_aux l hr.le hr' hq hz
    have hc (z : ℝ) : |D a b z| = (1/(4*r))*F ((a-q*z)/r) := by
      have hx : a/q-r*((a-q*z)/r)/q = z := by field_simp; ring
      dsimp only [D, F]
      rw [hx, abs_mul, abs_of_pos (by positivity : 0 < 1/(4*r))]
    change Integrable (fun z => |D a b z|) ∧ (∫ z, |D a b z|) ≤ _
    simp_rw [hc]
    constructor
    · exact integrable_parent_pullback hd.1.abs a hq' hr
    · rw [integral_parent_pullback F a hq' hr]
      have hh : 1/(4*q) ≤ (1/16:ℝ) := by
        apply one_div_le_one_div_of_le (by norm_num)
        linarith
      calc
        _ ≤ (1/16)*(12*r*(4:ℝ)^l) := mul_le_mul hh hd.2
          (integral_nonneg (fun u => abs_nonneg _)) (by norm_num)
        _ = _ := by ring
  exact integral_wordPair_abs_le m _ (fun v w => (hD v w).1) (fun v w => (hD v w).2)

private theorem integrable_frozenTail_aux (l : ℕ) (z : ℝ) : Integrable (frozenTail l z) := by
  have hT : 0 < (4:ℝ)^l := by positivity
  unfold frozenTail
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro v _
  apply integrable_finsetSum
  intro w _
  simpa only [one_mul, add_assoc] using integrable_scaledTent_affine hT (by norm_num : (0:ℝ)<1)
    ((1-z)*differencePrefix v + z*differencePrefix w)

private theorem parent_four_le {m : ℕ} (v w : DifferenceWord m) : 4 ≤ kernelA v + kernelB w := by
  linarith [(kernelA_mem_Icc v).1, (kernelB_mem_Icc w).1, kernelScale_pos m]

private theorem integrable_parentFrozenKernel (m l : ℕ) : Integrable (parentFrozenKernel m l) := by
  have he (z : ℝ) : parentFrozenKernel m l z = (kernelScale m)^2 *
      ∑ v : DifferenceWord m, ∑ w : DifferenceWord m,
        (1/(4*kernelScale m))*frozenTail l (kernelA v/(kernelA v + kernelB w))
          ((kernelA v - (kernelA v+kernelB w)*z)/kernelScale m) := by
    simp only [parentFrozenKernel, kernelAverage, ← mul_sum]
    ring
  change Integrable (fun z => parentFrozenKernel m l z)
  simp_rw [he]
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro v _
  apply integrable_finsetSum
  intro w _
  exact integrable_parent_pullback (integrable_frozenTail_aux l _) _
    (by linarith [parent_four_le v w]) (kernelScale_pos m)

private theorem parentFrozenKernel_increment (m l : ℕ) :
    (∫ z : ℝ, |parentFrozenKernel m (l+1) z - parentFrozenKernel m l z|) ≤
      (1/16:ℝ)*kernelAverage m (fun a b =>
        ∫ u : ℝ, |frozenTail (l+1) (a/(a+b)) u - frozenTail l (a/(a+b)) u|) := by
  let r := kernelScale m
  have hr : 0 < r := kernelScale_pos m
  let F (a b u : ℝ) := frozenTail (l+1) (a/(a+b)) u - frozenTail l (a/(a+b)) u
  let D (v w : DifferenceWord m) (z : ℝ) := (1/(4*r))*F (kernelA v) (kernelB w)
      ((kernelA v-(kernelA v+kernelB w)*z)/r)
  have he (z : ℝ) : parentFrozenKernel m (l+1) z - parentFrozenKernel m l z =
      (kernelScale m)^2 * ∑ v, ∑ w, D v w z := by
    simp only [parentFrozenKernel, kernelAverage, D, F, r, ← mul_sub, ← sum_sub_distrib, ← mul_sum]
    ring
  have hp (v w) : Integrable (fun z => |D v w z|) ∧ (∫ z, |D v w z|) ≤
      (1/16:ℝ)*(∫ u, |F (kernelA v) (kernelB w) u|) := by
    let a := kernelA v
    let b := kernelB w
    have hq := parent_four_le v w
    have hq' : 0 < a+b := by change 0 < kernelA v+kernelB w; linarith
    have hc (z : ℝ) : |D v w z| = (1/(4*r))*|F a b ((a-(a+b)*z)/r)| := by
      dsimp only [D]; rw [abs_mul, abs_of_pos (by positivity : 0 < 1/(4*r))]
    simp_rw [hc]
    constructor
    · exact integrable_parent_pullback
        ((integrable_frozenTail_aux (l+1) _).sub' (integrable_frozenTail_aux l _)).abs a hq' hr
    · rw [integral_parent_pullback (fun u => |F a b u|) a hq' hr]
      exact mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (by norm_num) (by change 16 ≤ 4*(kernelA v+kernelB w); linarith))
        (integral_nonneg (fun _ => abs_nonneg _))
  simp_rw [he]
  apply (integral_wordPair_abs_le_sum m D (fun v w => (hp v w).1)).trans
  calc
    _ ≤ (kernelScale m)^2 * ∑ v, ∑ w, (1/16:ℝ)*(∫ u, |F (kernelA v) (kernelB w) u|) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => sum_le_sum fun w _ => (hp v w).2) (sq_nonneg _)
    _ = _ := by simp only [F, kernelAverage, ← mul_sum]; ring

/-- The consecutive angular increment reduced to the average of the frozen
spatial increments at the same parent ratios. -/
theorem triangleKernel_increment_le_frozenTail (m l : ℕ) :
    (∫ z : ℝ, |triangleKernel (m+l+1) z - triangleKernel (m+l) z|) ≤
      (15/4:ℝ)*kernelScale m*(4:ℝ)^l + (1/16:ℝ)*kernelAverage m (fun a b =>
        ∫ u : ℝ, |frozenTail (l+1) (a/(a+b)) u - frozenTail l (a/(a+b)) u|) := by
  let H (n : ℕ) := triangleKernel (m+n)
  let P := parentFrozenKernel m
  have hi (n : ℕ) : Integrable (H n) := by
    simpa only [one_mul] using integrable_triangleKernel_mul (m+n) (continuous_const (y := (1 : ℝ)))
  have hj (n : ℕ) : Integrable (P n) := integrable_parentFrozenKernel _ _
  have h (z : ℝ) : |H (l+1) z - H l z| ≤ |H (l+1) z - P (l+1) z| +
      |P (l+1) z - P l z| + |H l z - P l z| := by
    calc
      _ = |((H (l+1) z - P (l+1) z) + (P (l+1) z - P l z)) + (P l z - H l z)| := by ring_nf
      _ ≤ _ := by
        apply (abs_add_le _ _).trans
        rw [abs_sub_comm (P l z)]
        gcongr
        exact abs_add_le _ _
  have hA := ((hi (l+1)).sub' (hj (l+1))).abs
  have hB := ((hj (l+1)).sub' (hj l)).abs
  have hC := ((hi l).sub' (hj l)).abs
  have hp := integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => abs_nonneg (H (l+1) z-H l z))
    ((hA.add hB).add hC) (Filter.Eventually.of_forall h)
  change _ ≤ ∫ z, |H (l+1) z - P (l+1) z| + |P (l+1) z-P l z| + |H l z-P l z| at hp
  have hAB : Integrable (fun z => |H (l+1) z - P (l+1) z| + |P (l+1) z-P l z|) := hA.add hB
  rw [integral_add hAB hC, integral_add hA hB] at hp
  change (∫ z, |H (l+1) z - H l z|) ≤ _
  apply hp.trans
  have h₁ := triangleKernel_parentFrozen_L1 m (l+1)
  have h₂ := parentFrozenKernel_increment m l
  have h₃ := triangleKernel_parentFrozen_L1 m l
  dsimp only [H,P]
  rw [pow_succ] at h₁
  linarith only [h₁,h₂,h₃]

end Favard
