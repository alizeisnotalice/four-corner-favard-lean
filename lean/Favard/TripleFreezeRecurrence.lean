import Favard.TripleFreezeChart
import Favard.TripleFreezeCondition
import Favard.CubicCoefficientsMollifier

/-! The one-step estimate for the actual stopped smoothing costs. The conditional
Fourier estimate is used before any absolute value is taken over individual tails. -/
noncomputable section
open MeasureTheory Set Filter
namespace Favard.TripleFreeze
open TripleGeometry

private theorem reveal_le (s : ℕ) : reveal s ≤ s := by unfold reveal; omega

private theorem scale_split (s : ℕ) :
    kernelScale s = kernelScale (reveal s)*kernelScale (s-reveal s) := by
  unfold kernelScale
  rw [← pow_add, Nat.add_sub_of_le (reveal_le s)]

private theorem frequency_div_mesh (s : ℕ) :
    cubicFreezeFrequency s / cubicFreezeMesh s = (kernelScale s)⁻¹ := by
  rw [cubicFreezeFrequency_eq_pow, cubicFreezeMesh_eq_kernelScale]
  change (4:ℝ)^(s-reveal s)/kernelScale (reveal s)=_
  rw [scale_split s, mul_inv]
  have he (n : ℕ) : (kernelScale n)⁻¹ = (4:ℝ)^n := by simp [kernelScale, inv_pow]
  simp only [he, div_eq_mul_inv, mul_comm]

private theorem mollified_eq (φ : ℝ → ℝ) (s : ℕ) (x : ℝ) :
    mollified φ s x = cubicMollifier φ (cubicFreezeFrequency s / cubicFreezeMesh s) x := by
  rw [frequency_div_mesh]
  simp only [mollified, cubicMollifier, div_eq_mul_inv, mul_comm x]

private theorem mollified_succ_eq (φ : ℝ → ℝ) (s : ℕ) (x : ℝ) :
    mollified φ (s+1) x = cubicMollifier φ (4*cubicFreezeFrequency s / cubicFreezeMesh s) x := by
  rw [mul_div_assoc, frequency_div_mesh]
  have h : (kernelScale (s+1))⁻¹ = 4*(kernelScale s)⁻¹ := by
    rw [kernelScale_succ, div_eq_mul_inv, mul_inv, inv_inv]
    exact mul_comm _ _
  simp only [mollified, cubicMollifier, div_eq_mul_inv, h, mul_comm x]

private theorem eventually_support_inside_mesh {R : ℝ} (hR : 0 ≤ R) :
    ∃ N : ℕ, ∀ s ≥ N, R*kernelScale s ≤ kernelScale (reveal s) := by
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt R (by norm_num : (1:ℝ) < 4)
  refine ⟨4*l, fun s hs => ?_⟩
  have hm : l ≤ s-reveal s := by unfold reveal; omega
  have hr : R * kernelScale l ≤ 1 := calc
    _ ≤ (4:ℝ)^l * kernelScale l := mul_le_mul_of_nonneg_right hl.le (kernelScale_pos _).le
    _ = 1 := by unfold kernelScale; rw [← mul_pow]; norm_num
  rw [scale_split, ← mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (scale_antitone hm) hR |> fun h => h.trans hr) |> fun h =>
    mul_le_of_le_one_right (kernelScale_pos _).le h

private theorem mollified_nonneg {φ : ℝ → ℝ} {M : ℝ} (hφ : ∀ x, φ x ∈ Icc 0 M)
    (s : ℕ) (x : ℝ) : 0 ≤ mollified φ s x :=
  mul_nonneg (inv_nonneg.mpr (kernelScale_pos s).le) (hφ _).1

private theorem mollified_le {φ : ℝ → ℝ} {M : ℝ} (hφ : ∀ x, φ x ∈ Icc 0 M)
    (s : ℕ) (x : ℝ) : mollified φ s x ≤ (kernelScale s)⁻¹*M :=
  mul_le_mul_of_nonneg_left (hφ _).2 (inv_nonneg.mpr (kernelScale_pos s).le)

private theorem measurable_mollified_height {φ : ℝ → ℝ} (hφ : Measurable φ) (j s : ℕ) :
    Measurable (fun ω => mollified φ s (height j ω)) :=
  (hφ.comp ((measurable_center_height j).2.div_const _)).const_mul _

theorem smoothingCost_nonneg {G : Set ℝ} {C M : ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ x, φ x ∈ Icc 0 M) (j s : ℕ) :
    0 ≤ smoothingCost G C φ j s :=
  integral_nonneg (fun _ => Set.indicator_nonneg (fun _ _ => mollified_nonneg hφ _ _) _)

private theorem smoothingCost_initial_bound {G : Set ℝ} {C M : ℝ} {φ : ℝ → ℝ}
    (hm : Measurable φ) (hφ : ∀ x, φ x ∈ Icc 0 M) (j s N : ℕ) (hs : s ≤ N) :
    smoothingCost G C φ j s ≤ (kernelScale N)⁻¹*M := by
  have hM : 0 ≤ M := (hφ 0).1.trans (hφ 0).2
  have hB : 0 ≤ (kernelScale N)⁻¹*M :=
    mul_nonneg (inv_nonneg.mpr (kernelScale_pos N).le) hM
  refine (integral_mono (integrable_active_mollified G C φ hm hφ j s s)
    (integrable_const ((kernelScale N)⁻¹*M)) ?_).trans_eq (by simp)
  intro ω
  by_cases ha : ω ∈ Active G C j s
  · rw [indicator_of_mem ha]
    exact (mollified_le hφ s _).trans (mul_le_mul_of_nonneg_right
      (by simpa only [one_div] using one_div_le_one_div_of_le (kernelScale_pos _) (scale_antitone hs)) hM)
  · rw [indicator_of_notMem ha]
    exact hB

private theorem mollified_eq_zero {φ : ℝ → ℝ} {R x : ℝ}
    (hR : ∀ x, R < |x| → φ x = 0) (s : ℕ) (hx : R*kernelScale s < |x|) :
    mollified φ s x = 0 := by
  unfold mollified
  rw [hR _ (by rw [abs_div, abs_of_pos (kernelScale_pos s)]; exact (lt_div_iff₀ (kernelScale_pos s)).2 hx),
    mul_zero]

private theorem integral_mollified_freeze {φ : ℝ → ℝ} {L C M : ℝ} {G : Set ℝ}
    (hm : Measurable φ) (hφ : ∀ x, φ x ∈ Icc 0 M) (hL : 0 ≤ L)
    (hLip : ∀ x y, |φ x-φ y| ≤ L*|x-y|) {j s : ℕ}
    {u : Snapshot j (reveal s) (reveal s)} (ha : u ∈ closeRecord G C j s) :
    (∫ τ, mollified φ (s+1) (height j (merge j (reveal s) (reveal s) u τ)) -
      mollified φ s (height j (merge j (reveal s) (reveal s) u τ)) ∂law) ≤
    (∫ τ, mollified φ (s+1) (readHeight j (reveal s) u +
      kernelScale (reveal s)*rotatedTerm G C j s u τ) -
      mollified φ s (readHeight j (reveal s) u +
      kernelScale (reveal s)*rotatedTerm G C j s u τ) ∂law) +
    17*L*(6+10*(C+1))*cubicFreezeFrequency s^2 := by
  let m := reveal s
  let d := kernelScale m
  let f (τ : Omega) := height j (merge j m m u τ)
  let g (τ : Omega) := readHeight j m u + d*rotatedTerm G C j s u τ
  let A := 17*L*(6+10*(C+1))*cubicFreezeFrequency s^2
  have hf : Measurable f :=
    (measurable_center_height j).2.comp ((measurable_merge ..).comp (measurable_const.prodMk measurable_id))
  have hg : Measurable g :=
    ((measurable_linearTail ..).const_mul d).const_add _
  have hi (l : ℕ) (v : Omega → ℝ) (hv : Measurable v) :
      Integrable (fun τ => mollified φ l (v τ)) law := by
    apply Integrable.of_bound (C := (kernelScale l)⁻¹*M)
    · exact ((hm.comp (hv.div_const _)).const_mul _).aestronglyMeasurable
    · exact ae_of_all _ fun τ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mollified_nonneg hφ _ _)]
        exact mollified_le hφ _ _
  change (∫ τ, mollified φ (s+1) (f τ)-mollified φ s (f τ) ∂law) ≤
    (∫ τ, mollified φ (s+1) (g τ)-mollified φ s (g τ) ∂law)+A
  have hfi : Integrable (fun τ => mollified φ (s+1) (f τ)-mollified φ s (f τ)) law :=
    (hi (s+1) f hf).sub (hi s f hf)
  have hgi : Integrable (fun τ => mollified φ (s+1) (g τ)-mollified φ s (g τ)) law :=
    (hi (s+1) g hg).sub (hi s g hg)
  rw [← show (∫ _τ : Omega, A ∂law) = A by simp, ← integral_add hgi (integrable_const A)]
  apply integral_mono hfi (hgi.add (integrable_const A))
  intro τ
  have herr : |f τ-g τ| ≤ (6+10*(C+1))*d^2 := by
    simpa only [f, g, sub_add_eq_sub_sub] using rotated_error ha τ
  rw [← show cubicFreezeMesh s = d from cubicFreezeMesh_eq_kernelScale s] at herr
  have hd : 0 < cubicFreezeMesh s := by rw [cubicFreezeMesh_eq_kernelScale]; exact kernelScale_pos _
  have hT : 0 < cubicFreezeFrequency s := by unfold cubicFreezeFrequency; positivity
  have hcont := (abs_le.mp (abs_cubicMollifier_freeze_contrast_le hL hLip hd hT herr)).2
  change mollified φ (s+1) (f τ)-mollified φ s (f τ) ≤
    (mollified φ (s+1) (g τ)-mollified φ s (g τ))+A
  rw [mollified_eq _ s (f τ), mollified_eq _ s (g τ),
    mollified_succ_eq _ s (f τ), mollified_succ_eq _ s (g τ)]
  dsimp only [A]
  linarith only [hcont]


/-- The conditional linear contrast on the fresh independent rows. -/
def frozenLinContrast (G : Set ℝ) (C : ℝ) (φ : ℝ → ℝ) (j s : ℕ)
    (u : Snapshot j (reveal s) (reveal s)) : ℝ :=
  ∫ τ, mollified φ (s+1) (readHeight j (reveal s) u +
    kernelScale (reveal s)*rotatedTerm G C j s u τ) -
    mollified φ s (readHeight j (reveal s) u +
    kernelScale (reveal s)*rotatedTerm G C j s u τ) ∂law

theorem frozenLinContrast_eq_integral (G : Set ℝ) (C : ℝ) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (j s : ℕ) (u : Snapshot j (reveal s) (reveal s)) :
    let m := reveal s
    let d := cubicFreezeMesh s
    let T := cubicFreezeFrequency s
    let a := readHeight j m u
    frozenLinContrast G C φ j s u =
      ∫ y, cubicMollifier φ (4*T/d) (a+d*y)-cubicMollifier φ (T/d) (a+d*y)
        ∂(linearTailLaw (goodAngle G C j s u) (kernelScale (j+1)*readR j m u) (readR j m u)) := by
  dsimp only
  unfold linearTailLaw frozenLinContrast
  rw [integral_map (measurable_linearTail ..).aemeasurable]
  · apply integral_congr_ae
    refine ae_of_all _ fun τ => ?_
    let t := rotatedTerm G C j s u τ
    let a := readHeight j (reveal s) u
    change mollified φ (s+1) (a+kernelScale (reveal s)*t) -
      mollified φ s (a+kernelScale (reveal s)*t) =
      cubicMollifier φ (4*cubicFreezeFrequency s/cubicFreezeMesh s) (a+cubicFreezeMesh s*t) -
      cubicMollifier φ (cubicFreezeFrequency s/cubicFreezeMesh s) (a+cubicFreezeMesh s*t)
    rw [mollified_succ_eq φ s, mollified_eq φ s]
    have hd : kernelScale (reveal s) = cubicFreezeMesh s := (cubicFreezeMesh_eq_kernelScale s).symm
    rw [hd]
  · apply Measurable.aestronglyMeasurable
    unfold cubicMollifier
    fun_prop

open scoped Classical in
/-- Only active rows within a single frozen height window can contribute. Their
total weight is bounded by the coarser stopped smoothing expectation. -/
private theorem near_prefix_cap {G : Set ℝ} {C M : ℝ} {φ : ℝ → ℝ}
    (hC : 0 ≤ C) (hm : Measurable φ) (hφ : ∀ x, φ x ∈ Icc 0 M)
    (hplateau : ∀ x, |x| ≤ 23 → 1 ≤ φ x) (j s : ℕ) :
    (∑ u : Snapshot j (reveal s) (reveal s),
      if u ∈ closeRecord G C j s ∧ |readHeight j (reveal s) u| ≤ 12*kernelScale (reveal s)
      then (Fintype.card (Snapshot j (reveal s) (reveal s)) : ℝ)⁻¹ else 0)
      ≤ cubicFreezeMesh s * smoothingCost G C φ j (reveal s) := by
  let m := reveal s
  let d := kernelScale m
  let D : Set (Snapshot j m m) := {u | u ∈ closeRecord G C j s ∧ |readHeight j m u| ≤ 12*d}
  let V : Omega → ℝ := fun ω => if snapshot j m m ω ∈ D then 1 else 0
  have hd : 0 < d := kernelScale_pos m
  have hM : Measurable V :=
    (measurable_of_countable (f := fun u : Snapshot j m m => if u ∈ D then (1:ℝ) else 0)).comp
      (measurable_snapshot ..)
  have hI : Integrable V law := by
    refine Integrable.of_bound hM.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    unfold V
    split_ifs <;> simp
  have hex : (∫ ω, V ω ∂law) =
      ∑ u : Snapshot j m m, if u ∈ D then (Fintype.card (Snapshot j m m):ℝ)⁻¹ else 0 := by
    rw [integral_freeze j m m V hM hI]
    simp only [V, snapshot_merge, integral_const, probReal_univ, one_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    split_ifs <;> simp
  rw [← show (∑ u : Snapshot j m m, if u ∈ D then (Fintype.card (Snapshot j m m):ℝ)⁻¹ else 0) =
    (∑ u : Snapshot j (reveal s) (reveal s),
      if u ∈ closeRecord G C j s ∧ |readHeight j (reveal s) u| ≤ 12*kernelScale (reveal s)
      then (Fintype.card (Snapshot j (reveal s) (reveal s)):ℝ)⁻¹ else 0) from rfl, ← hex,
    cubicFreezeMesh_eq_kernelScale]
  change (∫ ω, V ω ∂law) ≤ d*(∫ ω, (Active G C j m).indicator
    (fun η => mollified φ m (height j η)) ω ∂law)
  rw [← integral_const_mul]
  apply integral_mono hI ((integrable_active_mollified G C φ hm hφ j m m).const_mul d)
  intro ω
  change V ω ≤ d * (Active G C j m).indicator (fun η => mollified φ m (height j η)) ω
  by_cases hu : snapshot j m m ω ∈ D
  · change snapshot j m m ω ∈ closeRecord G C j s ∧
      |readHeight j m (snapshot j m m ω)| ≤ 12*d at hu
    rw [show V ω = 1 by exact ite_eq_left hu]
    have ha : ω ∈ Active G C j s := by
      rw [← merge_recover j m m ω]
      exact (active_merge ..).mpr hu.1
    have ha' := active_antitone G hC j (reveal_le s) ha
    have hh : |height j ω| ≤ 23*d := by
      have he : readHeight j m (snapshot j m m ω) = starHeight j m ω := by
        rw [← merge_recover j m m ω, starHeight_merge, snapshot_merge]
      have h := abs_sub_le (height j ω) (starHeight j m ω) 0
      simp only [sub_zero] at h
      rw [he] at hu
      linarith only [h, hu.2, height_variation j m ω]
    rw [indicator_of_mem ha']
    have hp : 1 ≤ φ (height j ω/d) := hplateau _ (by
      rw [abs_div, abs_of_pos hd]; exact (div_le_iff₀ hd).2 (by simpa [mul_comm] using hh))
    simpa [mollified, d, ← mul_assoc, mul_inv_cancel₀ hd.ne'] using hp
  · rw [show V ω = 0 by exact ite_eq_right hu]
    exact mul_nonneg hd.le (Set.indicator_nonneg (fun η _ => mollified_nonneg hφ m (height j η)) ω)

set_option maxHeartbeats 900000 in
open scoped Classical in
theorem smoothingCost_step {G : Set ℝ} {C M L K R : ℝ} {φ : ℝ → ℝ}
    (hC : 0 ≤ C) (hm : Measurable φ) (hφ : ∀ x, φ x ∈ Icc 0 M)
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hLip : ∀ x y, |φ x-φ y| ≤ L*|x-y|)
    (hplateau : ∀ x, |x| ≤ 23 → 1 ≤ φ x) (hsupp : ∀ x, R < |x| → φ x = 0)
    (j s : ℕ) (hmesh : R*kernelScale s ≤ kernelScale (reveal s))
    (hlinear : ∀ u ∈ closeRecord G C j s,
      frozenLinContrast G C φ j s u ≤ K * (cubicFreezeFrequency s)^(-(1/16):ℝ) /
        cubicFreezeMesh s) :
    smoothingCost G C φ j (s+1) ≤ smoothingCost G C φ j s +
      max (17*L*(6+10*(C+1))) K * cubicFreezeError (1/16) s *
        smoothingCost G C φ j (reveal s) := by
  let m := reveal s
  let d := kernelScale m
  let ActiveRows := (Finset.univ : Finset (Snapshot j m m)).filter (· ∈ closeRecord G C j s)
  let NearRows := (Finset.univ : Finset (Snapshot j m m)).filter (|readHeight j m ·| ≤ 12*d)
  let w : Snapshot j m m → ℝ := fun _ => (Fintype.card (Snapshot j m m):ℝ)⁻¹
  let Δ : Omega → ℝ := fun ω => mollified φ (s+1) (height j ω) - mollified φ s (height j ω)
  let Δu : Snapshot j m m → ℝ := fun u => ∫ τ, Δ (merge j m m u τ) ∂law
  have hi (l : ℕ) := integrable_active_mollified G C φ hm hφ j s l
  have hmon : smoothingCost G C φ j (s+1) ≤
      ∫ ω, (Active G C j s).indicator (fun η => mollified φ (s+1) (height j η)) ω ∂law := by
    apply integral_mono (integrable_active_mollified G C φ hm hφ j (s+1) (s+1)) (hi (s+1))
    intro ω
    exact indicator_le_indicator_of_subset (active_antitone G hC j (Nat.le_succ s))
      (fun η => mollified_nonneg hφ _ (height j η)) ω
  have hΔ : Measurable Δ := (measurable_mollified_height hm _ _).sub (measurable_mollified_height hm _ _)
  have hD : Integrable ((Active G C j s).indicator Δ) law := by
    rw [Set.indicator_sub]
    exact (hi (s+1)).sub (hi s)
  have hdiff : (∫ ω, (Active G C j s).indicator Δ ω ∂law) =
      ∑ u ∈ ActiveRows, w u*Δu u := by
    rw [integral_freeze j m m _ (hΔ.indicator (active_measurable G C j s)) hD, Finset.mul_sum]
    simp only [ActiveRows, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases ha : u ∈ closeRecord G C j s
    · rw [ite_eq_left ha]
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ (fun τ => indicator_of_mem ((active_merge ..).mpr ha) Δ)
    · rw [ite_eq_right ha]
      have heq : (∫ τ, (Active G C j s).indicator Δ (merge j m m u τ) ∂law) = 0 := by
        rw [← show (∫ _τ : Omega, (0:ℝ) ∂law) = 0 by simp]
        exact integral_congr_ae (ae_of_all _ fun τ =>
          indicator_of_notMem ((active_merge G C j s u τ).not.mpr ha) Δ)
      rw [heq, mul_zero]
  have hstep : smoothingCost G C φ j (s+1) ≤ smoothingCost G C φ j s +
      ∑ u ∈ ActiveRows, w u * Δu u := by
    rw [← hdiff, Set.indicator_sub, integral_sub (hi (s+1)) (hi s)]
    unfold smoothingCost at *
    linarith only [hmon]
  have hzero (u : Snapshot j m m) (hu : u ∉ NearRows) : Δu u ≤ 0 := by
    have hfar : 12*d < |readHeight j m u| := by simpa [NearRows] using hu
    have hn (τ : Omega) : d < |height j (merge j m m u τ)| := by
      have h := height_variation j m (merge j m m u τ)
      rw [starHeight_merge] at h
      have ht := abs_sub_le (readHeight j m u) (height j (merge j m m u τ)) 0
      rw [sub_zero, sub_zero, abs_sub_comm (readHeight j m u)] at ht
      linarith only [hfar, h, ht]
    have hmesh' : R*kernelScale (s+1) ≤ d :=
      (mul_le_mul_of_nonneg_left (scale_antitone (Nat.le_succ s)) hR).trans hmesh
    unfold Δu Δ
    simp_rw [fun τ : Omega => mollified_eq_zero hsupp _ (hmesh'.trans_lt (hn τ)),
      fun τ : Omega => mollified_eq_zero hsupp _ (hmesh.trans_lt (hn τ))]
    simp
  have hcost (u : Snapshot j m m) (hu : u ∈ ActiveRows ∩ NearRows) : Δu u ≤
      (17*L*(6+10*(C+1)))*cubicFreezeFrequency s^2 +
      K*(cubicFreezeFrequency s)^(-(1/16):ℝ)/cubicFreezeMesh s := by
    have ha : u ∈ closeRecord G C j s := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2
    have hlin := hlinear u ha
    unfold frozenLinContrast at hlin
    exact (integral_mollified_freeze hm hφ hL hLip ha).trans (by linarith only [hlin])
  have hcap : (∑ u ∈ ActiveRows ∩ NearRows, w u) ≤ cubicFreezeMesh s * smoothingCost G C φ j m := by
    have heq : ActiveRows ∩ NearRows = (Finset.univ : Finset (Snapshot j m m)).filter
        (fun u => u ∈ closeRecord G C j s ∧ |readHeight j m u| ≤ 12*d) := by
      ext u
      simp [ActiveRows, NearRows]
    rw [heq, Finset.sum_filter]
    exact near_prefix_cap hC hm hφ hplateau j s
  have hL' : 0 ≤ 17*L*(6+10*(C+1)) := by positivity
  exact cubicFreeze_step_of_prefix_cost ActiveRows NearRows s hL' hK
    (smoothingCost_nonneg hφ j m) (fun _ _ => by unfold w; positivity)
    hstep (fun u _ => hzero u) hcost hcap

/-- Summing the actual one-step estimates gives a bound uniform in the two split
depths once the frozen linear Fourier estimate is supplied. -/
theorem uniform_smoothingCost {G : Set ℝ} {C M L K R : ℝ} {φ : ℝ → ℝ}
    (hC : 0 ≤ C) (hm : Measurable φ) (hφ : ∀ x, φ x ∈ Icc 0 M)
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hLip : ∀ x y, |φ x-φ y| ≤ L*|x-y|)
    (hplateau : ∀ x, |x| ≤ 23 → 1 ≤ φ x) (hsupp : ∀ x, R < |x| → φ x = 0)
    (hlinear : ∀ j s (u : Snapshot j (reveal s) (reveal s)), u ∈ closeRecord G C j s →
      frozenLinContrast G C φ j s u ≤ K * (cubicFreezeFrequency s)^(-(1/16):ℝ) /
        cubicFreezeMesh s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j s : ℕ, smoothingCost G C φ j s ≤ B := by
  obtain ⟨N,hN⟩ := eventually_support_inside_mesh hR
  let B₀ := (kernelScale N)⁻¹*M
  let C' := max (17*L*(6+10*(C+1))) K
  have hM : 0 ≤ M := (hφ 0).1.trans (hφ 0).2
  have hB₀ : 0 ≤ B₀ := mul_nonneg (inv_nonneg.mpr (kernelScale_pos N).le) hM
  have hC' : 0 ≤ C' := hK.trans (le_max_right _ _)
  refine ⟨B₀*Real.exp (C'*cubicFreezeTotalError (1/16)), by positivity, fun j s => ?_⟩
  apply cubicFreeze_recurrence_bound (by norm_num : (0:ℝ) < 1/16) hC' hB₀ (N := N)
  · exact fun n hn => smoothingCost_initial_bound hm hφ j n N hn
  · exact fun n hn => smoothingCost_step hC hm hφ hL hK hR hLip hplateau hsupp j n
      (hN n hn) (hlinear j n)

end Favard.TripleFreeze
