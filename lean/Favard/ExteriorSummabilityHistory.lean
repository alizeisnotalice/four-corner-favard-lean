import Favard.ExteriorSummability
import Favard.Halving

/-! The finite history ratio and transfer of the exterior second inverse moment. -/
noncomputable section
open Set MeasureTheory Finset
namespace Favard

def exteriorHistory : ℕ → ℝ → ℝ
  | 0, t => max 1 (energyIncrement 0 t)
  | n+1,t => max (exteriorHistory n t) (energyIncrement (n+1) t)

def exteriorT (n : ℕ) (t : ℝ) := exteriorHistory n t / energyIncrement n t

def exteriorQ (j n : ℕ) (t : ℝ) := energyIncrement j t / energyIncrement n t

abbrev exteriorRho : ℝ := 2309/2000
abbrev exteriorTau : ℝ := 9/16

theorem exteriorHistory_one_le (n : ℕ) (t : ℝ) : 1 ≤ exteriorHistory n t := by
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih => exact ih.trans (le_max_left _ _)

theorem exteriorHistory_dominates {j n : ℕ} (hj : j ≤ n) (t : ℝ) : energyIncrement j t ≤ exteriorHistory n t := by
  induction n with
  | zero =>
    obtain rfl : j=0 := by omega
    exact le_max_right _ _
  | succ n ih =>
    obtain h | h := Nat.eq_or_lt_of_le hj
    · subst j; exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

theorem exteriorHistory_split {m n : ℕ} (hmn : m ≤ n) (t : ℝ) :
    exteriorHistory n t = exteriorHistory m t ∨ ∃ j ∈ Finset.Icc m n, exteriorHistory n t = energyIncrement j t := by
  induction n, hmn using Nat.le_induction with
  | base => exact Or.inl rfl
  | succ n h ih =>
    rcases le_total (energyIncrement (n+1) t) (exteriorHistory n t) with h₁ | h₁
    · rw [exteriorHistory, max_eq_left h₁]
      exact ih.imp_right fun ⟨j,hj,he⟩ => ⟨j,Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,(Finset.mem_Icc.mp hj).2.step⟩,he⟩
    · exact Or.inr ⟨n+1,Finset.mem_Icc.mpr ⟨h.step,le_rfl⟩,max_eq_right h₁⟩

theorem exterior_history_continuousOn (n : ℕ) : ContinuousOn (exteriorHistory n) (Icc (1/2:ℝ) 1) := by
  induction n with
  | zero => exact continuousOn_const.sup (continuousOn_energyIncrement 0)
  | succ n ih => exact ih.sup (continuousOn_energyIncrement _)

theorem exteriorT_continuousOn {a b : ℝ} (ha : 1/2 < a) (hb : b ≤ 1) (n : ℕ) : ContinuousOn (exteriorT n) (Icc a b) :=
  ((exterior_history_continuousOn n).mono (Icc_subset_Icc ha.le hb)).div
    ((continuousOn_energyIncrement n).mono (Icc_subset_Icc ha.le hb)) (fun _ ht => (energyIncrement_pos n (ha.trans_le ht.1) (ht.2.trans hb)).ne')

theorem exteriorQ_continuousOn {a b : ℝ} (ha : 1/2 < a) (hb : b ≤ 1) (j n : ℕ) : ContinuousOn (exteriorQ j n) (Icc a b) :=
  ((continuousOn_energyIncrement j).mono (Icc_subset_Icc ha.le hb)).div
    ((continuousOn_energyIncrement n).mono (Icc_subset_Icc ha.le hb)) (fun _ ht => (energyIncrement_pos n (ha.trans_le ht.1) (ht.2.trans hb)).ne')

/-- The instances `v=0,1,2` of relative-moments (1), written with ordinary integer powers. -/
def exteriorInverseMomentInput (a b C : ℝ) : Prop := ∀ (m l v : ℕ), l ≤ m → v ≤ 2 →
  (∫ t in Ioc a b, exteriorT m t ^ v * exteriorQ m (m+l) t ^ 2) ≤
    C*exteriorRho^l * ∫ t in Ioc a b, exteriorT m t ^ v

/-- Relative-moments (2) for the actual energy increments. -/
def exteriorDifferenceMomentInput (a b C : ℝ) : Prop := ∀ m l : ℕ, l ≤ m →
  (∫ t in Ioc a b, ((energyIncrement (m+l+1) t-energyIncrement (m+l) t)/energyIncrement m t)^2) ≤
    C*exteriorTau^l

theorem exteriorQ_sq_integral {a b C : ℝ} (h : exteriorInverseMomentInput a b C)
    {j n : ℕ} (hjn : j ≤ n) (hnj : n-j ≤ j) :
    (∫ t in Ioc a b, exteriorQ j n t^2) ≤ C*exteriorRho^(n-j)*volume.real (Ioc a b) := by
  simpa only [Nat.add_sub_of_le hjn, pow_zero, one_mul, integral_const, measureReal_restrict_apply_univ,
    smul_eq_mul, mul_one] using h j (n-j) 0 hnj (by decide)

/-- The old-prefix and individual late-prefix terms in the halving step for the second moment. -/
theorem exteriorT_sq_split {a b C : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hC : 0 ≤ C) (h : exteriorInverseMomentInput a b C) {m n : ℕ} (hmn : m ≤ n) (hnm : n-m ≤ m) :
    (∫ t in Ioc a b, exteriorT n t^2) ≤ C*exteriorRho^(n-m)*
      ((∫ t in Ioc a b, exteriorT m t^2) + ((n:ℝ)+1)*volume.real (Ioc a b)) := by
  let μ := volume.restrict (Ioc a b)
  let old (t : ℝ) := exteriorT m t^2 * exteriorQ m n t^2
  let late (j : ℕ) (t : ℝ) := exteriorQ j n t^2
  have ho : Integrable old μ := (((exteriorT_continuousOn ha hb _).pow 2).mul
    ((exteriorQ_continuousOn ha hb _ _).pow 2)).intervalIntegrable_of_Icc hab |>.1
  have hl (j : ℕ) : Integrable (late j) μ := (((exteriorQ_continuousOn ha hb _ _).pow 2).intervalIntegrable_of_Icc hab).1
  have hle : ∀ᵐ t ∂μ, exteriorT n t^2 ≤ old t + ∑ j ∈ Finset.Icc m n, late j t := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc a b) measurableSet_Ioc] with t ht
    rcases exteriorHistory_split hmn t with he | ⟨j,hj,he⟩
    · have he' : exteriorT n t = exteriorT m t*exteriorQ m n t := by
        unfold exteriorT exteriorQ; rw [he]; field_simp [(energyIncrement_pos m (ha.trans ht.1) (ht.2.trans hb)).ne']
      rw [he', mul_pow]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => sq_nonneg _)
    · have he' : exteriorT n t = exteriorQ j n t := by rw [exteriorT,he,exteriorQ]
      rw [he']; exact (Finset.single_le_sum (f := fun j => late j t) (fun _ _ => sq_nonneg _) hj).trans
        (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hJ := integral_mono_ae (((exteriorT_continuousOn ha hb _).pow 2).intervalIntegrable_of_Icc hab).1
    (ho.add (integrable_finsetSum _ (fun j _ => hl j))) hle
  change (∫ t, exteriorT n t^2 ∂μ) ≤ ∫ t, old t + ∑ j ∈ Finset.Icc m n, late j t ∂μ at hJ
  rw [integral_add ho (integrable_finsetSum _ fun j _ => hl j), integral_finsetSum _ fun j _ => hl j] at hJ
  have hOld : (∫ t, old t ∂μ) ≤ C*exteriorRho^(n-m)*(∫ t in Ioc a b, exteriorT m t^2) := by
    simpa only [old, μ, Nat.add_sub_of_le hmn] using h m (n-m) 2 hnm (by decide)
  let V := volume.real (Ioc a b)
  have hLate (j : ℕ) (hj : j ∈ Finset.Icc m n) : (∫ t, late j t ∂μ) ≤ C*exteriorRho^(n-m)*V := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hj
    apply (exteriorQ_sq_integral h h₂ (by omega)).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hC) (by positivity)
  have hs := Finset.sum_le_sum hLate
  simp only [sum_const, nsmul_eq_mul] at hs
  have hcard : ((Finset.Icc m n).card:ℝ) ≤ (n:ℝ)+1 := by rw [Nat.card_Icc]; exact_mod_cast (show n+1-m ≤ n+1 by omega)
  have hpos : 0 ≤ C*exteriorRho^(n-m)*V := mul_nonneg (mul_nonneg hC (by positivity)) (by positivity)
  apply hJ.trans
  dsimp only [V] at *
  nlinarith only [hOld,hs,mul_le_mul_of_nonneg_right hcard hpos]

/-- The polynomial loss on the full second history moment follows from (1) by halving. -/
theorem exteriorT_second_moment_polynomial {a b C : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hC : 0 < C) (h : exteriorInverseMomentInput a b C) :
    ∃ K : ℝ, 0 < K ∧ ∃ d : ℕ, ∀ n : ℕ, (∫ t in Ioc a b, exteriorT n t^2) ≤ K*((n:ℝ)+1)^d*exteriorRho^n := by
  let M (n : ℕ) := ∫ t in Ioc a b, exteriorT n t^2
  let Y (n : ℕ) := M n / exteriorRho^n
  let V := volume.real (Ioc a b)
  let L := 1+V
  have hV : 0 ≤ V := measureReal_nonneg
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hrec (n : ℕ) (hn : 2 ≤ n) : Y n ≤ (C*L)*(Y ((n+1)/2)+(n:ℝ)+1) := by
    let m := (n+1)/2
    have hmn : m ≤ n := by dsimp [m]; omega
    have hn' : n-m ≤ m := by dsimp [m]; omega
    have hr (j : ℕ) : 1 ≤ exteriorRho^j := one_le_pow₀ (by norm_num)
    have hM (j : ℕ) : 0 ≤ M j := integral_nonneg (fun _ => sq_nonneg _)
    have hY : 0 ≤ Y m := div_nonneg (hM _) ((by positivity) : (0:ℝ) ≤ exteriorRho^m)
    have hp : exteriorRho^n = exteriorRho^(n-m)*exteriorRho^m := by rw [← pow_add, Nat.sub_add_cancel hmn]
    have hsplit := exteriorT_sq_split ha hab hb hC.le h hmn hn'
    change M n ≤ C*exteriorRho^(n-m)*(M m + ((n:ℝ)+1)*V) at hsplit
    have hnorm : Y n ≤ C*(Y m + ((n:ℝ)+1)*V) := by
      apply (div_le_iff₀ (by positivity : 0 < exteriorRho^n)).mpr
      rw [hp]; apply hsplit.trans
      have he : Y m * exteriorRho^m = M m := div_mul_cancel₀ _ (by positivity)
      have hx := le_mul_of_one_le_right (mul_nonneg (by positivity : (0:ℝ)≤n+1) hV) (hr m)
      calc
        _ ≤ C*exteriorRho^(n-m)*(M m + (((n:ℝ)+1)*V)*exteriorRho^m) := by gcongr
        _ = _ := by rw [← he]; ring
    refine hnorm.trans ?_
    change _ ≤ C*L*(Y m+(n:ℝ)+1)
    rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ hC.le
    dsimp [L]; nlinarith only [hY,hV,mul_nonneg hV hY,Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨K,hK,d,hd⟩ := polynomial_of_halving (mul_pos hC (by linarith : 0 < L)) Y hrec
  exact ⟨K,hK,d,fun n => (div_le_iff₀ (by positivity : 0 < exteriorRho^n)).mp (hd n)⟩

/-- Control of the history by the actual costs already spent. -/
theorem exteriorT_cost_pointwise (m : ℕ) {t : ℝ} (ht : 1/2 < t) (hu : t ≤ 1) :
    exteriorT m t ≤ 2 + 1/tilt t + 2*m + ∑ j ∈ range m, recipCost t j := by
  have hmax (k : ℕ) : exteriorHistory k t ≤ energy (k+1) t := by
    have hsingle (j : ℕ) : energyIncrement j t ≤ energy (j+1) t := by
      unfold energyIncrement; linarith [energy_ge_one j t,energy_ge_one (j+1) t]
    induction k with
    | zero => exact max_le (energy_ge_one _ _) (hsingle _)
    | succ k ih => exact max_le (ih.trans (energy_le_succ _ _)) (hsingle _)
  have h := div_le_div_of_nonneg_right (hmax m) (energyIncrement_nonneg m t)
  have hid : (energy (m+1) t)/(energyIncrement m t) = energy m t/energyIncrement m t+2 := by
    field_simp [(energyIncrement_pos m ht hu).ne']; unfold energyIncrement; ring
  rw [hid] at h
  change exteriorHistory m t / energyIncrement m t ≤ _
  linarith only [h,energy_ratio_bound (j:=m) (le_refl m) ht hu]

/-- Unnormalized first moment of the history ratio, with a factor only linear in earlier costs. -/
theorem exteriorT_integral_prefix {a b : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ m : ℕ, (∫ t in Ioc a b, exteriorT m t) ≤
      K*((m:ℝ)+1) + ∑ j ∈ range m, ∫ t in a..b, recipCost t j := by
  let V := volume.real (Ioc a b)
  let P := ∫ t in Ioc a b, 1/tilt t
  let K := 1+2*V+|P|
  have hV : 0 ≤ V := measureReal_nonneg
  have hK : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg P]
  refine ⟨K,hK,?_⟩
  intro m
  let μ := volume.restrict (Ioc a b)
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hI : Integrable (fun t => 1/tilt t) μ := (intervalIntegrable_recipTilt ha hab).1
  have hJ (j : ℕ) : Integrable (fun t => recipCost t j) μ := (intervalIntegrable_recipCost j ha hab hb).1
  have h₁ : Integrable (fun t => (2+2*(m:ℝ)) + 1/tilt t) μ := (integrable_const _).add hI
  have hle : (∫ t, exteriorT m t ∂μ) ≤ ∫ t, ((2+2*(m:ℝ))+1/tilt t) + ∑ j ∈ range m, recipCost t j ∂μ := by
    apply integral_mono_ae (((exteriorT_continuousOn ha hb m).intervalIntegrable_of_Icc hab).1)
      (h₁.add (integrable_finsetSum _ (fun j _ => hJ j)))
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc a b) measurableSet_Ioc] with t ht
    simp only [Pi.add_apply]
    linarith only [exteriorT_cost_pointwise m (ha.trans ht.1) (ht.2.trans hb)]
  rw [integral_add h₁ (integrable_finsetSum _ fun j _ => hJ j),integral_finsetSum _ fun j _ => hJ j,
    integral_add (integrable_const _) hI,integral_const] at hle
  simp only [intervalIntegral.integral_of_le hab]
  apply hle.trans; apply add_le_add_left
  change (volume.restrict (Ioc a b)).real Set.univ*(2+2*(m:ℝ)) + P ≤ _
  rw [measureReal_restrict_apply_univ]; change V * _ + P ≤ K * _
  dsimp [K]; nlinarith only [le_abs_self P, mul_nonneg (abs_nonneg P) (Nat.cast_nonneg (α:=ℝ) m), Nat.cast_nonneg (α:=ℝ) m]

end Favard
