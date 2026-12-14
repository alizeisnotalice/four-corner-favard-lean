import Favard.InverseBinsGlobal
import Favard.InverseSlope
import Favard.Halving

/-! Conditional inverse moments with arbitrary positive growth and an integer exponent.
The balanced endpoint uses exponent five. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

def historyInverseMomentInput (p : ℕ) (a b C rho : ℝ) : Prop := ∀ (m l v : ℕ), l ≤ m → v ≤ p →
  (∫ t in Ioc a b, exteriorT m t ^ v * exteriorQ m (m+l) t ^ p) ≤
    C*rho^l * ∫ t in Ioc a b, exteriorT m t ^ v

theorem historyInverseMomentInput_of_kernel (p : ℕ) {a b C rho : ℝ} (ha : 1/2 < a) (hab : a < b) (hb : b ≤ 1)
    (hC : 0 ≤ C) (hrho : 0 ≤ rho)
    (hker : ∀ (m l v : ℕ), l ≤ m → v ≤ p →
      (∫ z in Icc (a/(1+a)) (b/(1+b)), trianglePrefixRatio m z ^ v *
        (triangleKernel m z / triangleKernel (m+l) z)^p) ≤
        C*rho^l * ∫ z in Icc (a/(1+a)) (b/(1+b)), trianglePrefixRatio m z ^ v) :
    historyInverseMomentInput p a b (4*C) rho := by
  obtain ⟨ha',_,hb'⟩ := compact_slope_endpoints ha hab hb
  let J := Icc (a/(1+a)) (b/(1+b))
  have hp (n : ℕ) {z : ℝ} (hz : z ∈ J) : 0 < triangleKernel n z :=
    triangleKernel_pos_of_interior n ⟨ha'.le.trans hz.1,hz.2.trans hb'⟩
      (by linarith : 0 < 6*(a/(1+a))-2) (abs_movingStart_le_of_mem_Icc ⟨hz.1,hz.2.trans hb'⟩)
  intro m l v hl hv
  let W (z : ℝ) := trianglePrefixRatio m z ^ v
  let Q (z : ℝ) := (triangleKernel m z / triangleKernel (m+l) z)^p
  have hW : ContinuousOn W J := by
    apply ContinuousOn.pow
    apply ContinuousOn.div _ (continuous_triangleKernel _).continuousOn (fun z hz => (hp m hz).ne')
    exact (continuous_const.sup (Continuous.finset_sup'_apply _ fun i _ => continuous_triangleKernel i)).continuousOn
  have hQ : ContinuousOn Q J :=
    ((continuous_triangleKernel m).continuousOn.div (continuous_triangleKernel _).continuousOn
      (fun z hz => (hp _ hz).ne')).pow _
  have hW₀ (z) (hz : z ∈ J) : 0 ≤ W z :=
    pow_nonneg (div_nonneg (le_max_of_le_left zero_le_one) (hp _ hz).le) _
  have hQ₀ (z) (hz : z ∈ J) : 0 ≤ Q z := pow_nonneg (div_nonneg (hp _ hz).le (hp _ hz).le) _
  have hleft := (compact_slope_integral_compare ha.le hab.le hb (hW.mul hQ)
    (fun z hz => mul_nonneg (hW₀ z hz) (hQ₀ z hz))).2
  have hright := (compact_slope_integral_compare ha.le hab.le hb hW hW₀).1
  have he (t) (ht : t ∈ Icc a b) : exteriorT m t ^ v = W (t/(1+t)) :=
    congrArg (fun x : ℝ => x^v) (exteriorT_eq_trianglePrefixRatio m (ha.le.trans ht.1) (ht.2.trans hb))
  have he' (t) (ht : t ∈ Icc a b) : exteriorQ m (m+l) t ^ p = Q (t/(1+t)) := by
    rw [exteriorQ, energyIncrement_eq_triangleKernel m (ha.le.trans ht.1) (ht.2.trans hb),
      energyIncrement_eq_triangleKernel (m+l) (ha.le.trans ht.1) (ht.2.trans hb)]
  rw [← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Icc (fun t ht => congrArg₂ (· * ·) (he t ht) (he' t ht)),
    setIntegral_congr_fun measurableSet_Icc he]
  calc
    _ ≤ 4*(∫ z in J, W z*Q z) := hleft
    _ ≤ 4*(C*rho^l * ∫ z in J, W z) :=
      mul_le_mul_of_nonneg_left (hker m l v hl hv) (by norm_num)
    _ ≤ 4*(C*rho^l * ∫ t in Icc a b, W (t/(1+t))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hright (by positivity)) (by norm_num)
    _ = _ := by ring

theorem history_inverse_integral {p : ℕ} {a b C rho : ℝ} (h : historyInverseMomentInput p a b C rho)
    {j n : ℕ} (hjn : j ≤ n) (hnj : n-j ≤ j) :
    (∫ t in Ioc a b, exteriorQ j n t^p) ≤ C*rho^(n-j)*volume.real (Ioc a b) := by
  simpa only [Nat.add_sub_of_le hjn, pow_zero, one_mul, integral_const, measureReal_restrict_apply_univ,
    smul_eq_mul, mul_one] using h j (n-j) 0 hnj (Nat.zero_le p)

/-- The old-prefix and individual late-prefix terms in the halving step. -/
theorem history_inverse_split {p : ℕ} {a b C rho : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hC : 0 ≤ C) (hrho : 1 ≤ rho) (h : historyInverseMomentInput p a b C rho) {m n : ℕ} (hmn : m ≤ n) (hnm : n-m ≤ m) :
    (∫ t in Ioc a b, exteriorT n t^p) ≤ C*rho^(n-m)*
      ((∫ t in Ioc a b, exteriorT m t^p) + ((n:ℝ)+1)*volume.real (Ioc a b)) := by
  have ht₀ (j : ℕ) (t : ℝ) : 0 ≤ exteriorT j t :=
    div_nonneg (zero_le_one.trans (exteriorHistory_one_le _ _)) (energyIncrement_nonneg _ _)
  have hq₀ (j k : ℕ) (t : ℝ) : 0 ≤ exteriorQ j k t :=
    div_nonneg (energyIncrement_nonneg _ _) (energyIncrement_nonneg _ _)
  let μ := volume.restrict (Ioc a b)
  let old (t : ℝ) := exteriorT m t^p * exteriorQ m n t^p
  let late (j : ℕ) (t : ℝ) := exteriorQ j n t^p
  have ho : Integrable old μ := (((exteriorT_continuousOn ha hb _).pow p).mul
    ((exteriorQ_continuousOn ha hb _ _).pow p)).intervalIntegrable_of_Icc hab |>.1
  have hl (j : ℕ) : Integrable (late j) μ := (((exteriorQ_continuousOn ha hb _ _).pow p).intervalIntegrable_of_Icc hab).1
  have hle : ∀ᵐ t ∂μ, exteriorT n t^p ≤ old t + ∑ j ∈ Finset.Icc m n, late j t := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc a b) measurableSet_Ioc] with t ht
    rcases exteriorHistory_split hmn t with he | ⟨j,hj,he⟩
    · have he' : exteriorT n t = exteriorT m t*exteriorQ m n t := by
        unfold exteriorT exteriorQ; rw [he]; field_simp [(energyIncrement_pos m (ha.trans ht.1) (ht.2.trans hb)).ne']
      rw [he', mul_pow]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => pow_nonneg (hq₀ _ _ _) _)
    · have he' : exteriorT n t = exteriorQ j n t := by rw [exteriorT,he,exteriorQ]
      rw [he']; exact (Finset.single_le_sum (f := fun j => late j t) (fun j _ => pow_nonneg (hq₀ j n t) _) hj).trans
        (le_add_of_nonneg_left (mul_nonneg (pow_nonneg (ht₀ _ _) _) (pow_nonneg (hq₀ _ _ _) _)))
  have hJ := integral_mono_ae (((exteriorT_continuousOn ha hb _).pow p).intervalIntegrable_of_Icc hab).1
    (ho.add (integrable_finsetSum _ (fun j _ => hl j))) hle
  change (∫ t, exteriorT n t^p ∂μ) ≤ ∫ t, old t + ∑ j ∈ Finset.Icc m n, late j t ∂μ at hJ
  rw [integral_add ho (integrable_finsetSum _ fun j _ => hl j), integral_finsetSum _ fun j _ => hl j] at hJ
  have hOld : (∫ t, old t ∂μ) ≤ C*rho^(n-m)*(∫ t in Ioc a b, exteriorT m t^p) := by
    simpa only [old, μ, Nat.add_sub_of_le hmn] using h m (n-m) p hnm le_rfl
  let V := volume.real (Ioc a b)
  have hLate (j : ℕ) (hj : j ∈ Finset.Icc m n) : (∫ t, late j t ∂μ) ≤ C*rho^(n-m)*V := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hj
    apply (history_inverse_integral h h₂ (by omega)).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hrho (by omega)) hC) (by positivity)
  have hs := Finset.sum_le_sum hLate
  simp only [sum_const, nsmul_eq_mul] at hs
  have hcard : ((Finset.Icc m n).card:ℝ) ≤ (n:ℝ)+1 := by rw [Nat.card_Icc]; exact_mod_cast (show n+1-m ≤ n+1 by omega)
  have hpos : 0 ≤ C*rho^(n-m)*V := mul_nonneg (mul_nonneg hC (pow_nonneg (zero_le_one.trans hrho) _)) (by positivity)
  apply hJ.trans
  dsimp only [V] at *
  nlinarith only [hOld,hs,mul_le_mul_of_nonneg_right hcard hpos]

/-- The polynomial loss on the full history moment follows from (1) by halving. -/
theorem history_inverse_moment_polynomial {p : ℕ} {a b C rho : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hC : 0 < C) (hrho : 1 ≤ rho) (h : historyInverseMomentInput p a b C rho) :
    ∃ K : ℝ, 0 < K ∧ ∃ d : ℕ, ∀ n : ℕ, (∫ t in Ioc a b, exteriorT n t^p) ≤ K*((n:ℝ)+1)^d*rho^n := by
  let M (n : ℕ) := ∫ t in Ioc a b, exteriorT n t^p
  let Y (n : ℕ) := M n / rho^n
  let V := volume.real (Ioc a b)
  let L := 1+V
  have hV : 0 ≤ V := measureReal_nonneg
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hrec (n : ℕ) (hn : 2 ≤ n) : Y n ≤ (C*L)*(Y ((n+1)/2)+(n:ℝ)+1) := by
    let m := (n+1)/2
    have hmn : m ≤ n := by dsimp [m]; omega
    have hn' : n-m ≤ m := by dsimp [m]; omega
    have hr (j : ℕ) : 1 ≤ rho^j := one_le_pow₀ hrho
    have hM (j : ℕ) : 0 ≤ M j := integral_nonneg (fun t => pow_nonneg (div_nonneg (zero_le_one.trans (exteriorHistory_one_le _ _)) (energyIncrement_nonneg _ _)) _)
    have hY : 0 ≤ Y m := div_nonneg (hM _) (pow_nonneg (zero_le_one.trans hrho) _)
    have hp : rho^n = rho^(n-m)*rho^m := by rw [← pow_add, Nat.sub_add_cancel hmn]
    have hsplit := history_inverse_split ha hab hb hC.le hrho h hmn hn'
    change M n ≤ C*rho^(n-m)*(M m + ((n:ℝ)+1)*V) at hsplit
    have hnorm : Y n ≤ C*(Y m + ((n:ℝ)+1)*V) := by
      apply (div_le_iff₀ (pow_pos (zero_lt_one.trans_le hrho) _)).mpr
      rw [hp]; apply hsplit.trans
      have he : Y m * rho^m = M m := div_mul_cancel₀ _ (pow_pos (zero_lt_one.trans_le hrho) _).ne'
      have hx := le_mul_of_one_le_right (mul_nonneg (by positivity : (0:ℝ)≤n+1) hV) (hr m)
      calc
        _ ≤ C*rho^(n-m)*(M m + (((n:ℝ)+1)*V)*rho^m) := by gcongr
        _ = _ := by rw [← he]; ring
    refine hnorm.trans ?_
    change _ ≤ C*L*(Y m+(n:ℝ)+1)
    rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ hC.le
    dsimp [L]; nlinarith only [hY,hV,mul_nonneg hV hY,Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨K,hK,d,hd⟩ := polynomial_of_halving (mul_pos hC (by linarith : 0 < L)) Y hrec
  exact ⟨K,hK,d,fun n => (div_le_iff₀ (pow_pos (zero_lt_one.trans_le hrho) _)).mp (hd n)⟩


/-- The spatial inverse moment gives the polynomial history estimate for the actual rates. -/
theorem history_inverse_moment_of_spatial (p : ℕ) {a b rho : ℝ}
    (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1) (hrho : 1 ≤ rho)
    (hsp : ∀ r ∈ Ioo (0:ℝ) 1, ∃ H ≥ 0, ∀ z ∈ Icc (a/(1+a)) (b/(1+b)), ∀ n : ℕ,
      (∫ x in Icc (-1+r) (1-r), (relativeProfile n z x)⁻¹^p) ≤ H*rho^n) :
    ∃ K : ℝ, 0 < K ∧ ∃ d : ℕ, ∀ n : ℕ,
      (∫ t in Ioc a b, exteriorT n t^p) ≤ K*((n:ℝ)+1)^d*rho^n := by
  rcases hab.eq_or_lt with rfl | hab
  · exact ⟨1,zero_lt_one,0,fun n => by simp [pow_nonneg (zero_le_one.trans hrho) n]⟩
  obtain ⟨ha',hab',hb'⟩ := compact_slope_endpoints ha hab hb
  obtain ⟨C,hC,hker⟩ := inverseBins_global_of_bound ha' hab' hb' (zero_le_one.trans hrho) p hsp
  have hInv := historyInverseMomentInput_of_kernel p ha hab hb hC (zero_le_one.trans hrho) hker
  apply history_inverse_moment_polynomial ha hab.le hb (C:=4*C+1) (by positivity) hrho
  intro m l v hl hv
  apply (hInv m l v hl hv).trans
  have hnon : 0 ≤ ∫ t in Ioc a b, exteriorT m t^v :=
    integral_nonneg fun t => pow_nonneg (div_nonneg
      (zero_le_one.trans (exteriorHistory_one_le _ _)) (energyIncrement_nonneg _ _)) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
    (pow_nonneg (zero_le_one.trans hrho) _)) hnon

end Favard
