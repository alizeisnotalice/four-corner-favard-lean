import Favard.RefinedInverseSmooth
import Favard.DensityIncrement
import Favard.RatioWindow

/-! The diagonal weight in the long inverse moment. The 21/20 angular
moment follows from the actual L¹ increments and the difference-prefix cap. -/
noncomputable section
open Set Finset MeasureTheory
namespace Favard

/-- The active ratios meet two adjacent slope windows of depth n. -/
theorem refined_triangleKernel_cap (n : ℕ) (z : ℝ) : triangleKernel n z ≤ (21/2:ℝ)*(3/2:ℝ)^n := by
  classical
  let δ := kernelScale n
  let f (a b : ℝ) := tent ((a-(a+b)*z)/δ)
  let l (a b : ℝ) := if a/(a+b) ∈ Set.Icc (z-δ) (z-δ+δ) then (1:ℝ) else 0
  let r (a b : ℝ) := if a/(a+b) ∈ Set.Icc z (z+δ) then (1:ℝ) else 0
  have hδ : 0 < δ := kernelScale_pos n
  have hf (a b : ℝ) (ha : a ∈ Set.Icc (2:ℝ) 4) (hb : b ∈ Set.Icc (2:ℝ) 4) : f a b ≤ l a b+r a b := by
    have hs : 0 < a+b := by linarith only [ha.1,hb.1]
    by_cases h : 0 < f a b
    · have ht : f a b ≤ 1 := by unfold f tent; exact max_le (by linarith [abs_nonneg ((a-(a+b)*z)/δ)]) zero_le_one
      have hp : |(a-(a+b)*z)/δ| < 1 := by
        unfold f tent at h
        exact sub_pos.mp ((lt_max_iff.mp h).resolve_right (lt_irrefl _))
      have hr : |a/(a+b)-z| ≤ δ := by
        rw [show a/(a+b)-z=(a-(a+b)*z)/(a+b) by field_simp,abs_div,abs_of_pos hs,div_le_iff₀ hs]
        rw [abs_div,abs_of_pos hδ,div_lt_iff₀ hδ,one_mul] at hp
        exact hp.le.trans (by nlinarith only [ha.1,hb.1,hδ.le])
      rcases le_or_gt (a/(a+b)) z with hq | hq
      · have hl : a/(a+b) ∈ Set.Icc (z-δ) (z-δ+δ) :=
          ⟨by linarith only [(abs_le.mp hr).1],by linarith only [hq]⟩
        exact ht.trans (by dsimp [l,r]; rw [if_pos hl]; split <;> norm_num)
      · have hR : a/(a+b) ∈ Set.Icc z (z+δ) := ⟨hq.le,by linarith only [(abs_le.mp hr).2]⟩
        exact ht.trans (by dsimp [l,r]; rw [if_pos hR]; split <;> norm_num)
    · exact (le_of_not_gt h).trans (by dsimp [l,r]; split <;> split <;> norm_num)
  have hsum : kernelAverage n f ≤ kernelAverage n l+kernelAverage n r := by
    unfold kernelAverage
    rw [← mul_add, ← sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => by
      rw [← sum_add_distrib]
      exact sum_le_sum fun b _ => hf _ _
        ⟨by linarith only [(kernelA_mem_Icc a).1,hδ.le],by linarith only [(kernelA_mem_Icc a).2,hδ.le]⟩
        ⟨by linarith only [(kernelB_mem_Icc b).1,hδ.le],by linarith only [(kernelB_mem_Icc b).2,hδ.le]⟩) (by positivity)
  have hl := kernelAverage_ratio_window (j := n) (m := n) le_rfl (z-δ)
  have hr := kernelAverage_ratio_window (j := n) (m := n) le_rfl z
  unfold triangleKernel
  change 1/(4*δ)*kernelAverage n f ≤ _
  calc
    _ ≤ 1/(4*δ)*(42*(3/8:ℝ)^n) := mul_le_mul_of_nonneg_left (hsum.trans (by
      change kernelAverage n l ≤ _ at hl
      change kernelAverage n r ≤ _ at hr
      linarith only [hl,hr])) (by positivity)
    _ = _ := by
      have he : (3/8:ℝ)^n = δ*(3/2:ℝ)^n := by
        dsimp [δ,kernelScale]; rw [← mul_pow]; norm_num
      rw [he]; field_simp [hδ.ne']; ring

theorem refined_rate_cap (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ioc (1/2:ℝ) 1) :
    energyIncrement n t ≤ (21/2:ℝ)*(3/2:ℝ)^n := by
  rw [energyIncrement_eq_triangleKernel n ht.1.le ht.2]
  exact refined_triangleKernel_cap _ _

private theorem refined_weighted_rpow_sum {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {p : ℝ} (hp : 1 ≤ p) (w f : ι → ℝ) (hw : ∀ j ∈ S, 0 < w j) (hf : ∀ j ∈ S, 0 ≤ f j) :
    (∑ j ∈ S, f j)^p ≤ (∑ j ∈ S, w j)^(p-1) * ∑ j ∈ S, (f j)^p/(w j)^(p-1) := by
  let W := ∑ j ∈ S, w j
  have hW : 0 < W := sum_pos hw hS
  have hs : ∑ j ∈ S, w j/W = 1 := by rw [← sum_div]; exact div_self hW.ne'
  have h := (convexOn_rpow hp).map_sum_le (t := S) (w := fun j => w j/W) (p := fun j => f j/w j)
    (fun j hj => div_nonneg (hw j hj).le hW.le) hs (fun j hj => div_nonneg (hf j hj) (hw j hj).le)
  simp only [smul_eq_mul] at h
  have he : (∑ j ∈ S, (w j/W)*(f j/w j)) = (∑ j ∈ S, f j)/W := by
    rw [Finset.sum_div]
    exact sum_congr rfl (fun j hj => by field_simp [(hw j hj).ne',hW.ne'])
  rw [he,Real.div_rpow (sum_nonneg hf) hW.le,div_le_iff₀ (Real.rpow_pos_of_pos hW _)] at h
  apply h.trans_eq
  rw [Finset.sum_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [Real.div_rpow (hf j hj) (hw j hj).le, Real.rpow_sub hW,Real.rpow_sub (hw j hj),Real.rpow_one,Real.rpow_one]
  field_simp [hW.ne',(hw j hj).ne',(Real.rpow_pos_of_pos (hw j hj) p).ne']
  <;> ring

/-- The full basic band carries a uniform 21/20 moment of the original rate. -/
theorem refined_rate_moment : ∃ C ≥ 0, ∀ n,
    (∫ t in Set.Ioc (1/2:ℝ) 1, (energyIncrement n t)^(21/20:ℝ)) ≤ C := by
  let J := Set.Ioc (1/2:ℝ) 1
  let q : ℝ := 21/20
  let F : ℕ → ℝ → ℝ
    | 0 => energyIncrement 0
    | j+1 => fun t => |energyIncrement (j+1) t-energyIncrement j t|
  let w (j : ℕ) : ℝ := (3/4:ℝ)^j
  let A : ℝ := 105/4
  let B := densityRatio * (2:ℝ)^(1/20:ℝ)
  let C₀ := (21/2:ℝ)^q/2
  let C₁ := 4*variationConstant*(A/(3/4))^(1/20:ℝ)
  have hq : 1 ≤ q := by dsimp [q]; norm_num
  have hB : 0 ≤ B := by dsimp [B]; positivity [densityRatio_mem.1.le]
  have hB' : B < 1 := by
    have hpow : (2:ℝ)^(1/20:ℝ) = (4:ℝ)^(1/40:ℝ) := by
      rw [show (4:ℝ)=(2:ℝ)^2 by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
      norm_num
    rw [show B=densityRatio*(2:ℝ)^(1/20:ℝ) by rfl,hpow,densityRatio,← Real.rpow_add (by norm_num)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [densityExponent_gt])
  have hnn (j : ℕ) {t : ℝ} (ht : t ∈ J) : 0 ≤ F j t := by
    cases j with
    | zero => exact (energyIncrement_pos 0 ht.1 ht.2).le
    | succ j => exact abs_nonneg _
  have hcont (j : ℕ) : ContinuousOn (F j) (Set.Icc (1/2:ℝ) 1) := by
    cases j with
    | zero => exact continuousOn_energyIncrement 0
    | succ j => exact ((continuousOn_energyIncrement (j+1)).sub (continuousOn_energyIncrement j)).abs
  have hInt (j : ℕ) : IntegrableOn (fun t => (F j t)^q/(w j)^(q-1)) J :=
    (((hcont j).rpow_const (fun _ _ => Or.inr (zero_le_one.trans hq))).div_const _).intervalIntegrable_of_Icc (by norm_num) |>.1
  have hF₀ : (∫ t in J, (F 0 t)^q/(w 0)^(q-1)) ≤ C₀ := by
    have h := setIntegral_mono_on (hInt 0) (integrable_const ((21/2:ℝ)^q)) measurableSet_Ioc (fun t ht => by
      change (energyIncrement 0 t)^q/((3/4:ℝ)^0)^(q-1) ≤ (21/2:ℝ)^q
      rw [pow_zero,Real.one_rpow,div_one]
      exact Real.rpow_le_rpow (hnn 0 ht) (by simpa using refined_rate_cap 0 ht) (zero_le_one.trans hq))
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num : (1/2:ℝ) ≤ 1),smul_eq_mul] at h
    exact h.trans_eq (by dsimp [C₀]; ring)
  have hFS (j : ℕ) : (∫ t in J, (F (j+1) t)^q/(w (j+1))^(q-1)) ≤ C₁*B^j := by
    have hcap (t : ℝ) (ht : t ∈ J) : F (j+1) t ≤ A*(3/2:ℝ)^j := by
      have h₁ := refined_rate_cap j ht
      have h₂ := refined_rate_cap (j+1) ht
      rw [pow_succ] at h₂
      change |energyIncrement (j+1) t-energyIncrement j t| ≤ _
      have h₀ (n : ℕ) := (energyIncrement_pos n ht.1 ht.2).le
      have hs : |energyIncrement (j+1) t-energyIncrement j t| ≤
          |energyIncrement (j+1) t| + |energyIncrement j t| := by
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (energyIncrement (j+1) t) (-energyIncrement j t)
      exact hs.trans (by rw [abs_of_nonneg (h₀ (j+1)),abs_of_nonneg (h₀ j)]; dsimp [A]; linarith only [h₁,h₂])
    let scale := (A*(3/2:ℝ)^j)^(q-1)/(w (j+1))^(q-1)
    have hn : 0 ≤ q-1 := by linarith
    have hs : 0 ≤ scale := by dsimp [scale]; positivity
    have hmid := setIntegral_mono_on (hInt (j+1)) (((hcont (j+1)).const_mul scale).intervalIntegrable_of_Icc (by norm_num)).1
      measurableSet_Ioc (fun t ht => by
        change (F (j+1) t)^q/(w (j+1))^(q-1) ≤ scale*F (j+1) t
        have h := Real.rpow_le_rpow (hnn (j+1) ht) (hcap t ht) hn
        have hf : (F (j+1) t)^q = F (j+1) t * (F (j+1) t)^(q-1) := by
          calc
            _ = (F (j+1) t)^(1+(q-1)) := congrArg (fun x : ℝ => (F (j+1) t)^x) (by ring)
            _ = _ := by rw [Real.rpow_add_of_nonneg (hnn (j+1) ht) (by norm_num : 0≤(1:ℝ)) hn,Real.rpow_one]
        rw [hf]
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (hnn (j+1) ht)) (by positivity : 0≤(w (j+1))^(q-1))).trans_eq (by dsimp [scale]; ring))
    rw [integral_const_mul] at hmid
    refine hmid.trans ((mul_le_mul_of_nonneg_left (slopeVariation_decay j) hs).trans_eq ?_)
    have he : scale = (A/(3/4:ℝ))^(1/20:ℝ)*((2:ℝ)^j)^(1/20:ℝ) := by
      dsimp only [scale,w]
      rw [← Real.div_rpow (by positivity) (by positivity),show q-1=1/20 by norm_num [q],pow_succ (3/4:ℝ) j]
      have hp : (3/2:ℝ)^j = (2:ℝ)^j*(3/4:ℝ)^j := by rw [← mul_pow]; norm_num
      rw [hp,show A*((2:ℝ)^j*(3/4:ℝ)^j)/((3/4:ℝ)^j*(3/4)) = (A/(3/4:ℝ))*(2:ℝ)^j by
        field_simp [show (3/4:ℝ)^j ≠ 0 by positivity]]
      exact Real.mul_rpow (by dsimp [A]; positivity) (by positivity)
    rw [he,← Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 2)]
    dsimp only [C₁,B]
    rw [mul_pow]
    ring
  let C := (4:ℝ)^(q-1)*(C₀+C₁/(1-B))
  have hC : 0 ≤ C := by dsimp [C,C₀,C₁,A]; positivity [variationConstant_pos,(sub_pos.mpr hB').le]
  refine ⟨C,hC,fun n => ?_⟩
  have hw (j : ℕ) : 0 < w j := by dsimp [w]; positivity
  have hW : (∑ j ∈ range (n+1), w j) ≤ 4 := by
    have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (3/4:ℝ)<1)
    have h := hg.sum_le_tsum (range (n+1)) (fun j _ => pow_nonneg (by norm_num) j)
    rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (3/4:ℝ)<1)] at h
    norm_num at h
    exact h
  have hrate (t : ℝ) : ∀ n, energyIncrement n t ≤ ∑ j ∈ range (n+1), F j t := by
    intro n
    induction n with
    | zero => simp [F]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      change _ ≤ _ + |energyIncrement (n+1) t-energyIncrement n t|
      linarith only [ih,le_abs_self (energyIncrement (n+1) t-energyIncrement n t)]
  have hi : IntegrableOn (fun t => (energyIncrement n t)^q) J :=
    ((continuousOn_energyIncrement n).rpow_const (fun _ _ => Or.inr (zero_le_one.trans hq))).intervalIntegrable_of_Icc (by norm_num) |>.1
  have hi' : IntegrableOn (fun t => (4:ℝ)^(q-1)*∑ j ∈ range (n+1), (F j t)^q/(w j)^(q-1)) J :=
    (integrable_finsetSum _ fun j _ => hInt j).const_mul _
  have hmain := setIntegral_mono_on hi hi' measurableSet_Ioc (fun t ht => by
    have h₁ := Real.rpow_le_rpow (energyIncrement_pos n ht.1 ht.2).le (hrate t n) (zero_le_one.trans hq)
    have h₂ := refined_weighted_rpow_sum (S := range (n+1)) nonempty_range_add_one hq w (fun j => F j t) (fun j _ => hw j) (fun j _ => hnn j ht)
    exact (h₁.trans h₂).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (sum_nonneg (fun j hj => (hw j).le)) hW (sub_nonneg.mpr hq))
      (sum_nonneg fun j _ => div_nonneg (Real.rpow_nonneg (hnn j ht) _) (Real.rpow_nonneg (hw j).le _))))
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => hInt j)] at hmain
  apply hmain.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.sum_range_succ']
  have hg := (summable_geometric_of_lt_one hB hB').mul_left C₁
  have hS := (sum_le_sum (s:=range n) (fun j _ => hFS j)).trans
    (hg.sum_le_tsum _ (fun j _ => by positivity [variationConstant_pos]))
  rw [tsum_mul_left,tsum_geometric_of_lt_one hB hB'] at hS
  dsimp [C₁] at hS ⊢
  convert add_le_add hS hF₀ using 1 <;> ring

end Favard
#print axioms Favard.refined_triangleKernel_cap
#print axioms Favard.refined_rate_moment
