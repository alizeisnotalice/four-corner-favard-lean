import Favard.LocalConditional

/-! Pointwise localized increment for every bounded Lipschitz test. The
remaining majorant consists only of slope-dependent, unweighted quantities. -/
noncomputable section
open MeasureTheory Finset
open scoped NNReal
namespace Favard

theorem cornerMean_iterate_unit (j : ℕ) (t : ℝ) :
    (cornerMean t)^[j] (fun _ => (1:ℝ)) = fun _ => 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    norm_num [cornerMean,cornerPull]

theorem splitSum_unit_le (b s : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    (∑ j ∈ range b, middleCollision (s+(b-1-j)) t (fun _ => 1)) ≤ energy (s+b) t := by
  have he := delayEnergy_earliest_splits b s hl hu (LipschitzWith.const (α := ℝ) (1:ℝ))
    (by intro x; norm_num)
  simp only [delayEnergy,one_mul,splitSum,cornerMean_iterate_unit] at he
  have hp : 0 ≤ prefixDiagonal b s t (fun _ => 1) := by
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun i _ => integral_nonneg fun y => mul_nonneg zero_le_one (sq_nonneg _)
  unfold energy
  linarith only [he,hp]

private theorem local_power_ratio {i r j m l : ℕ} (hr : r ≤ i) (hjm : j+m+1+l = i) :
    (4:ℝ)^(i-r)/4^j/4^(m+1) = 4^l/4^r := by
  field_simp
  simp only [← pow_add]
  congr 1
  omega

/-- Sum of the conditioned changes over all earliest unequal-digit
classes. Nonnegative unweighted collision masses sum to at most E_i. -/
theorem local_offDiagonal_bound (i r s l : ℕ) (hlS : l ≤ s) (hs : s ≤ r) (hr : r ≤ i)
    {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) {g : ℝ → ℝ}
    (hL : LipschitzWith ((4:ℝ≥0)^(i-r)) g) (hb : ∀ x, |g x| ≤ 1) :
    |prefixOffDiagonal (i-s) (s+1) t g - prefixOffDiagonal (i-s) s t g| ≤
      ((4:ℝ)^l / (4:ℝ)^r)*(energy i t+energy (i+1) t) +
      (1/2:ℝ)*∑ j ∈ range (i-s), conditionalTailVariation (i-1-j-l) l (t/(1+t)) := by
  let b := i-s
  let R := (4:ℝ)^l / (4:ℝ)^r
  let U := fun s j : ℕ => middleCollision (s+(b-1-j)) t (fun _ => 1)
  let W := fun s j : ℕ => middleCollision (s+(b-1-j)) t ((cornerMean t)^[j] g)
  let A := fun j => conditionalTailVariation (i-1-j-l) l (t/(1+t))
  have hclass (j : ℕ) (hj : j ∈ range b) :
      |W (s+1) j - W s j| ≤ R*(U s j+U (s+1) j) + (1/2:ℝ)*A j := by
    let m := i-1-j-l
    have hj' : j < i-s := mem_range.mp hj
    have hjm : j+m+1+l=i := by dsimp [m]; omega
    have h₀ : l+m = s+(b-1-j) := by dsimp [m,b]; omega
    have h₁ : l+m+1 = (s+1)+(b-1-j) := by omega
    have hc := middleCollision_conditioned m l (by linarith : 0 ≤ t)
      (cornerMean_iterate_lipschitz j t hL) (cornerMean_iterate_bound j t hb)
    rw [h₁,h₀,add_comm (middleCollision _ t (fun _ => 1))] at hc
    simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat] at hc
    rw [local_power_ratio hr hjm] at hc
    exact hc
  have hsum (d : ℕ) : (∑ j ∈ range b, U d j) ≤ energy (d+b) t := splitSum_unit_le b d hl hu
  have h₀ := hsum s
  have h₁ := hsum (s+1)
  rw [show s+b=i by dsimp [b]; omega] at h₀
  rw [show s+1+b=i+1 by dsimp [b]; omega] at h₁
  rw [prefixOffDiagonal_eq_earliest_splits _ _ hl hu hL hb,prefixOffDiagonal_eq_earliest_splits _ _ hl hu hL hb]
  change |(∑ j ∈ range b, W (s+1) j) - ∑ j ∈ range b, W s j| ≤ _
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ range b, (R*(U s j+U (s+1) j)+(1/2:ℝ)*A j) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hclass)
    _ = R*((∑ j ∈ range b, U s j)+(∑ j ∈ range b, U (s+1) j)) +
        (1/2:ℝ)*∑ j ∈ range b, A j := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add h₀ h₁)
      (by dsimp [R]; positivity)) _

/-- The full pointwise local law, uniform in the test g. There is no
conditional angular, geometry, or stochastic hypothesis. Taking s=r/2
and l=r/8 gives the measurable majorant used in the logarithmic delay. -/
theorem local_increment_pointwise (i r s l : ℕ) (hlS : l ≤ s) (hs : s ≤ r) (hr : r ≤ i)
    {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) (D : ℝ) {g : ℝ → ℝ}
    (hL : LipschitzWith ((4:ℝ≥0)^(i-r)) g) (hb : ∀ x, |g x| ≤ 1) :
    |delayEnergy (i+1) t g - delayEnergy i t g - 2*D*(∫ x, g x ∂projectionLaw t)| ≤
      ((4:ℝ)^s/(4:ℝ)^r)*(energy s t+energy (s+1) t) + 2*|energyIncrement s t-D| +
      (((4:ℝ)^l/(4:ℝ)^r)*(energy i t+energy (i+1) t) +
      (1/2:ℝ)*∑ j ∈ range (i-s), conditionalTailVariation (i-1-j-l) l (t/(1+t))) := by
  let W := delayEnergy (i+1) t g - delayEnergy i t g
  let O := prefixOffDiagonal (i-s) (s+1) t g - prefixOffDiagonal (i-s) s t g
  let M := 2*D*(∫ x, g x ∂projectionLaw t)
  have hoff := local_offDiagonal_bound i r s l hlS hs hr hl hu hL hb
  have hd := localized_energy_increment_remainder i r s hs hr (by linarith : 0 ≤ t) D hL hb
  have hscale : ((4:ℝ)^(r-s))⁻¹ = (4:ℝ)^s/(4:ℝ)^r := by
    apply (eq_div_iff (by positivity : (4:ℝ)^r ≠ 0)).mpr
    conv_lhs => rw [show r=s+(r-s) by omega, pow_add]
    field_simp
    congr 1
    omega
  rw [hscale] at hd
  change |W-M| ≤ _
  have he : W-M = (W-O-M)+O := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hd hoff)


end Favard
