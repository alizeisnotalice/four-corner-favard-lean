import Favard.RelativeBands

/-! Summation of four-adic energy bands with the single-digit collision factor. -/
noncomputable section
open MeasureTheory Filter Finset Topology Set
namespace Favard.TiltedPositiveAngular

def endpointBandRate (r : ℝ) (e : Bool) : ℝ := relativeBandBase e * r

def endpointBandWeight (l q : ℕ) : ℝ :=
  if q ≤ l then (1/16:ℝ)^(l-q) else (1/256:ℝ)^(q-l)

def endpointBandDecay (r : ℝ) (e : Bool) (l q : ℕ) : ℝ :=
  relativeBandBase e ^ q * r ^ min q l * endpointBandWeight l q

private theorem endpointBandDecay_nonneg {r : ℝ} (hr : 0 ≤ r) (e : Bool) (l q : ℕ) :
    0 ≤ endpointBandDecay r e l q := by
  have h : 0 ≤ endpointBandWeight l q := by unfold endpointBandWeight; split <;> positivity
  have hb : 0 ≤ relativeBandBase e := by cases e <;> norm_num [relativeBandBase]
  unfold endpointBandDecay
  positivity

private theorem endpointBandDecay_below {r : ℝ} (hr : (1/9:ℝ) ≤ r) {e : Bool} {l q : ℕ} (h : q ≤ l) :
    endpointBandDecay r e l q ≤ endpointBandRate r e ^ l * (1/2:ℝ)^(l-q) := by
  have hlo : (1/16:ℝ) ≤ endpointBandRate r e * (1/2:ℝ) := by
    cases e <;> norm_num [endpointBandRate,relativeBandBase] <;> linarith
  have hR : 0 ≤ endpointBandRate r e := by cases e <;> norm_num [endpointBandRate,relativeBandBase] <;> linarith
  rw [endpointBandDecay, endpointBandWeight, ite_eq_left h, min_eq_left h, ← mul_pow]
  change endpointBandRate r e ^ q * (1/16:ℝ)^(l-q) ≤ _
  calc
    _ ≤ endpointBandRate r e ^ q * (endpointBandRate r e * (1/2:ℝ))^(l-q) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hlo _)
        (pow_nonneg hR _)
    _ = _ := by rw [mul_pow, ← mul_assoc, ← pow_add, Nat.add_sub_of_le h]

private theorem endpointBandDecay_above (r : ℝ) (e : Bool) (l n : ℕ) :
    endpointBandDecay r e l (l+n) =
      endpointBandRate r e ^ l * (relativeBandBase e * (1/256:ℝ))^n := by
  have hw : endpointBandWeight l (l+n) = (1/256:ℝ)^n := by
    by_cases h : l+n ≤ l
    · have : n = 0 := by omega
      simp [this, endpointBandWeight]
    · simp only [endpointBandWeight, ite_eq_right h, Nat.add_sub_cancel_left]
  rw [endpointBandDecay, hw, min_eq_right (by omega : l ≤ l+n), pow_add,
    endpointBandRate, mul_pow, mul_pow]
  ring

private theorem relativeBand_ratio_nonneg (e : Bool) :
    0 ≤ relativeBandBase e * (1/256:ℝ) := by
  cases e <;> norm_num [relativeBandBase]

private theorem relativeBand_ratio_le_half (e : Bool) :
    relativeBandBase e * (1/256:ℝ) ≤ 1/2 := by
  cases e <;> norm_num [relativeBandBase]

private theorem relativeGeometricHalf_partial (n : ℕ) :
    (∑ q ∈ range n, (1/2:ℝ)^q) ≤ 2 := by
  have h := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)
  refine (h.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq ?_
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem sum_endpointBandDecay_le {r : ℝ} (hr : (1/9:ℝ) ≤ r) (e : Bool) (l n : ℕ) :
    (∑ q ∈ range n, endpointBandDecay r e l q) ≤ 4 * endpointBandRate r e ^ l := by
  have hR : 0 ≤ endpointBandRate r e := by cases e <;> norm_num [endpointBandRate,relativeBandBase] <;> linarith
  have hnonneg := endpointBandDecay_nonneg (by linarith : 0 ≤ r) e l
  have hpow : 0 ≤ endpointBandRate r e ^ l := pow_nonneg hR l
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (show n ≤ l+n by omega))
    (fun q _ _ => hnonneg q)).trans ?_
  rw [sum_range_add]
  have hlo : (∑ q ∈ range l, endpointBandDecay r e l q) ≤ endpointBandRate r e ^ l * 2 := by
    calc
      _ ≤ ∑ q ∈ range l, endpointBandRate r e ^ l * (1/2:ℝ)^(l-1-q) := by
        apply sum_le_sum
        intro q hq
        have hq' := mem_range.mp hq
        refine (endpointBandDecay_below hr hq'.le).trans ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (by omega)) hpow
      _ ≤ _ := by
        rw [← mul_sum, sum_range_reflect (fun i => (1/2:ℝ)^i)]
        exact mul_le_mul_of_nonneg_left (relativeGeometricHalf_partial l) hpow
  have hhi : (∑ q ∈ range n, endpointBandDecay r e l (l+q)) ≤ endpointBandRate r e ^ l * 2 := by
    calc
      _ ≤ ∑ q ∈ range n, endpointBandRate r e ^ l * (1/2:ℝ)^q := by
        apply sum_le_sum
        intro q _
        rw [endpointBandDecay_above]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (relativeBand_ratio_nonneg e) (relativeBand_ratio_le_half e) q) hpow
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (relativeGeometricHalf_partial n) hpow
  linarith only [hlo, hhi]

theorem summable_endpointBandDecay (r : ℝ) (e : Bool) (l : ℕ) : Summable (endpointBandDecay r e l) := by
  apply (summable_nat_add_iff l).mp
  conv in endpointBandDecay r e l (_ + l) => rw [Nat.add_comm, endpointBandDecay_above]
  exact (summable_geometric_of_lt_one (relativeBand_ratio_nonneg e)
    ((relativeBand_ratio_le_half e).trans_lt (by norm_num))).mul_left _

theorem tsum_endpointBandDecay_le {r : ℝ} (hr : (1/9:ℝ) ≤ r) (e : Bool) (l : ℕ) :
    (∑' q, endpointBandDecay r e l q) ≤ 4 * endpointBandRate r e ^ l :=
  le_of_tendsto (summable_endpointBandDecay r e l).hasSum.tendsto_sum_nat
    (Eventually.of_forall (sum_endpointBandDecay_le hr e l))

private theorem endpointLowRate_le {r : ℝ} (hr : (1/9:ℝ) ≤ r) (e : Bool) (l : ℕ) :
    (1/16:ℝ)^l ≤ endpointBandRate r e ^ l := by
  refine pow_le_pow_left₀ (by norm_num) ?_ _
  cases e <;> norm_num [endpointBandRate, relativeBandBase] <;> linarith

/-- Sum the low band and all four-adic bands on the real line for an even integrable energy. -/
theorem integral_endpointBandDecay_bound {r : ℝ} (hr : (1/9:ℝ) ≤ r) {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (e : Bool) (l : ℕ) (hi : Integrable f) (he : Function.Even f)
    (hlow : (∫ s in (0:ℝ)..1, f s) ≤ C*(1/16:ℝ)^l)
    (hband : ∀ q : ℕ, (∫ s in (4:ℝ)^q..(4:ℝ)^(q+1), f s) ≤
      C*endpointBandDecay r e l q) :
    (∫ s, f s) ≤ 10*C*endpointBandRate r e ^ l := by
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)
  have ht := intervalIntegral_tendsto_integral hi (tendsto_neg_atTop_atBot.comp hpow) hpow
  apply le_of_tendsto ht (Eventually.of_forall fun n => ?_)
  change (∫ s in -((4:ℝ)^n)..(4:ℝ)^n, f s) ≤ _
  have hs := intervalIntegral.sum_integral_adjacent_intervals (a := fun q : ℕ => (4:ℝ)^q)
    (n := n) (fun q _ => hi.intervalIntegrable)
  rw [pow_zero] at hs
  have hpos : (∫ s in (1:ℝ)..(4:ℝ)^n, f s) ≤ 4*C*endpointBandRate r e ^ l := by
    rw [← hs]
    refine (sum_le_sum (fun q _ => hband q)).trans ?_
    rw [← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (sum_endpointBandDecay_le hr e l n) hC]
  have heq (s : ℝ) : f (-s) = f s := he s
  have hsym : (∫ s in -((4:ℝ)^n)..0, f s) = ∫ s in (0:ℝ)..(4:ℝ)^n, f s := by
    simpa only [heq, neg_zero] using
      (intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := (4:ℝ)^n) f).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hi.intervalIntegrable) (hi.intervalIntegrable), hsym,
    ← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := 1)
      (hi.intervalIntegrable) (hi.intervalIntegrable)]
  linarith only [hpos, hlow, mul_le_mul_of_nonneg_left (endpointLowRate_le hr e l) hC]

/-- Fubini reduces the angular-integrated estimate to the even one-variable bound. -/
theorem integral_integral_endpointBandDecay_bound {r : ℝ} (hr : (1/9:ℝ) ≤ r) {g : ℝ → ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hC : 0 ≤ C) (e : Bool) (l : ℕ)
    (hi : Integrable g.uncurry ((volume.restrict (Ioc a b)).prod volume))
    (he : ∀ z ∈ Ioc a b, Function.Even (g z))
    (hlow : (∫ z in a..b, ∫ s in (0:ℝ)..1, g z s) ≤ C*(1/16:ℝ)^l)
    (hband : ∀ q : ℕ, (∫ z in a..b, ∫ s in (4:ℝ)^q..(4:ℝ)^(q+1), g z s) ≤
      C*endpointBandDecay r e l q) :
    (∫ z in a..b, ∫ s, g z s) ≤ 10*C*endpointBandRate r e ^ l := by
  let f (s : ℝ) := ∫ z in a..b, g z s
  have hfi : Integrable f := by
    simpa only [f, intervalIntegral.integral_of_le hab, Function.uncurry] using
      hi.integral_prod_right
  have hfe : Function.Even f := by
    intro s
    simp only [f,intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun measurableSet_Ioc (fun z hz => he z hz s)
  have hswap (c d : ℝ) :
      (∫ s in c..d, f s) = ∫ z in a..b, ∫ s in c..d, g z s := by
    apply (intervalIntegral_intervalIntegral_swap ?_).symm
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, uIoc_of_le hab]
    exact hi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  rw [intervalIntegral_integral_swap (by simpa only [uIoc_of_le hab] using hi)]
  exact integral_endpointBandDecay_bound hr hC e l hfi hfe
    (by rwa [hswap]) (fun q => by rw [hswap]; exact hband q)

end Favard.TiltedPositiveAngular
