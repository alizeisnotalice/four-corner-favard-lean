import Favard.RefinedInverseWeighted
import Favard.InverseSlopeMap

/-! Short estimates for smoothed rates comparable to the original kernel.
The factor from comparability and from the angular Jacobian is paid once
per short step, never in the depth exponent of the spatial estimate. -/
noncomputable section
open Set MeasureTheory
namespace Favard

def refinedInverseWeight (d : ℕ → ℝ → ℝ) (p r : ℝ) (i m : ℕ) (z : ℝ) : ℝ :=
  (d i z/d m z)^p * (d i z)^r

theorem refined_inverseWeight_continuous {J : Set ℝ} {d : ℕ → ℝ → ℝ} {p r : ℝ}
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hd : ∀ j, ContinuousOn (d j) J)
    (hpos : ∀ z ∈ J, ∀ j, 0 < d j z) (i m : ℕ) : ContinuousOn (refinedInverseWeight d p r i m) J :=
  (((hd i).div (hd m) (fun z hz => (hpos z hz m).ne')).rpow_const (fun _ _ => Or.inr hp)).mul
    ((hd i).rpow_const (fun _ _ => Or.inr hr))

private theorem refined_inverseWeight_nonneg {d : ℕ → ℝ → ℝ} {z p r : ℝ}
    (hpos : ∀ j, 0 ≤ d j z) (i m : ℕ) : 0 ≤ refinedInverseWeight d p r i m z :=
  mul_nonneg (Real.rpow_nonneg (div_nonneg (hpos _) (hpos _)) _) (Real.rpow_nonneg (hpos _) _)

theorem refined_short_smoothKernel {a b ρ p r U : ℝ} (ha : 1/3 < a) (hab : a < b) (hb : b ≤ 1/2)
    (hρ : 0 ≤ ρ) (hp : 1 ≤ p) (hr : 0 ≤ r) (hU : 1 ≤ U) {d : ℕ → ℝ → ℝ}
    (hd : ∀ j, ContinuousOn (d j) (Set.Icc a b))
    (hc : ∀ z ∈ Set.Icc a b, ∀ j, triangleKernel j z ≤ U*d j z ∧ d j z ≤ U*triangleKernel j z)
    (hsp : ∀ e ∈ Set.Ioo (0:ℝ) 1, ∃ C ≥ 0, ∀ z ∈ Set.Icc a b, ∀ n : ℕ,
      IntegrableOn (fun x => ((relativeProfile n z x)⁻¹)^p) (Set.Icc (-1+e) (1-e)) ∧
      (∫ x in Set.Icc (-1+e) (1-e), ((relativeProfile n z x)⁻¹)^p) ≤ C*ρ^n) :
    ∃ C ≥ 0, ∀ i m n : ℕ, i ≤ m → m ≤ n → n ≤ 2*m →
      (∫ z in Set.Icc a b, refinedInverseWeight d p r i n z) ≤
        C*ρ^(n-m)*(∫ z in Set.Icc a b, refinedInverseWeight d p r i m z) := by
  obtain ⟨K,hK,h⟩ := refined_inverseWeightedKernel ha hab hb hρ hp hsp
  let ε := 6*a-2
  let E := Real.exp (384+1/ε)
  let H := U^2*E
  let B := (H^2)^p*H^r
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hU₀ : 0 < U := zero_lt_one.trans_le hU
  have hH : 0 < H := by dsimp [H,E]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsmall {z : ℝ} (hz : z ∈ Set.Icc a b) : z ∈ Set.Icc (1/3:ℝ) (1/2) := ⟨ha.le.trans hz.1,hz.2.trans hb⟩
  have hεz {z : ℝ} (hz : z ∈ Set.Icc a b) : |3-6*z| ≤ 1-ε := abs_movingStart_le_of_mem_Icc ⟨hz.1,hz.2.trans hb⟩
  have htri {z : ℝ} (hz : z ∈ Set.Icc a b) (j : ℕ) : 0 < triangleKernel j z :=
    triangleKernel_pos_of_interior j (hsmall hz) hε (hεz hz)
  have hpos {z : ℝ} (hz : z ∈ Set.Icc a b) (j : ℕ) : 0 < d j z :=
    pos_of_mul_pos_right ((htri hz j).trans_le (hc z hz j).1) hU₀.le
  refine ⟨(U^2)^p*K*B,by positivity,?_⟩
  intro i m n him hmn hnm
  let W := refinedInverseWeight d p r i m
  let Q (z : ℝ) := (triangleKernel m z / triangleKernel n z)^p
  have hW : ContinuousOn W (Set.Icc a b) := refined_inverseWeight_continuous (zero_le_one.trans hp) hr hd (fun _ => hpos) _ _
  have hW₀ {z : ℝ} (hz : z ∈ Set.Icc a b) : 0 ≤ W z := refined_inverseWeight_nonneg (fun j => (hpos hz j).le) _ _
  have hvar (j : ℕ) (hj : j ≤ m) {z z' : ℝ} (hz : z ∈ Set.Icc a b) (hz' : z' ∈ Set.Icc a b)
      (hgap : |z-z'| ≤ kernelScale m/32) : d j z ≤ H*d j z' := by
    have hcomp := triangleKernel_le_of_bin m j hj (hsmall hz') (hsmall hz) hε (hεz hz') (hεz hz) hgap
    have hscale : 8*|z-z'|/kernelScale m ≤ 1 := (div_le_iff₀ (kernelScale_pos _)).mpr
      (by linarith only [hgap,kernelScale_pos m])
    have hExp : Real.exp ((384+1/ε)*(8*|z-z'|/kernelScale m)) ≤ E :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) hscale)
    calc
      _ ≤ U*triangleKernel j z := (hc z hz j).2
      _ ≤ U*(E*triangleKernel j z') := mul_le_mul_of_nonneg_left
        (hcomp.trans (mul_le_mul_of_nonneg_right hExp (htri hz' j).le)) hU₀.le
      _ ≤ U*(E*(U*d j z')) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hc z' hz' j).1 (Real.exp_pos _).le) hU₀.le
      _ = _ := by dsimp [H]; ring
  have hosc (z) (hz : z ∈ Set.Icc a b) (z') (hz' : z' ∈ Set.Icc a b)
      (hgap : |z-z'| ≤ kernelScale m/32) : W z ≤ B*W z' := by
    have hrev : |z'-z| ≤ kernelScale m/32 := by rwa [abs_sub_comm]
    have hratio : d i z/d m z ≤ H^2*(d i z'/d m z') := by
      calc
        _ ≤ (H*d i z')/(d m z) := div_le_div_of_nonneg_right (hvar i him hz hz' hgap) (hpos hz _).le
        _ = (H^2*d i z')/(H*d m z) := by field_simp [hH.ne',(hpos hz _).ne']
        _ ≤ (H^2*d i z')/(d m z') := div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (hpos hz' i).le) (hpos hz' _) (hvar m le_rfl hz' hz hrev)
        _ = _ := by ring
    have hpow := Real.rpow_le_rpow (div_nonneg (hpos hz _).le (hpos hz _).le) hratio (zero_le_one.trans hp)
    have hpower := Real.rpow_le_rpow (hpos hz _).le (hvar i him hz hz' hgap) hr
    rw [Real.mul_rpow (sq_nonneg H) (div_nonneg (hpos hz' _).le (hpos hz' _).le)] at hpow
    rw [Real.mul_rpow hH.le (hpos hz' _).le] at hpower
    exact (mul_le_mul hpow hpower (Real.rpow_nonneg (hpos hz _).le _)
      (mul_nonneg (Real.rpow_nonneg (sq_nonneg H) _)
        (Real.rpow_nonneg (div_nonneg (hpos hz' i).le (hpos hz' m).le) _))).trans_eq (by dsimp [W,B,refinedInverseWeight]; ring)
  have hQ : ContinuousOn Q (Set.Icc a b) := ((continuous_triangleKernel _).continuousOn.div
    (continuous_triangleKernel _).continuousOn (fun _ hz => (htri hz n).ne')).rpow_const (fun _ _ => Or.inr (zero_le_one.trans hp))
  have hshort := h m (n-m) (show n-m ≤ m by omega) hW (fun _ => hW₀) hB hosc
  rw [Nat.add_sub_of_le hmn] at hshort
  have hpt (z) (hz : z ∈ Set.Icc a b) : refinedInverseWeight d p r i n z ≤ (U^2)^p*(W z*Q z) := by
    have hratio : d m z/d n z ≤ U^2*(triangleKernel m z/triangleKernel n z) := by
      calc
        _ ≤ (U*triangleKernel m z)/(d n z) := div_le_div_of_nonneg_right (hc z hz _).2 (hpos hz _).le
        _ = (U^2*triangleKernel m z)/(U*d n z) := by field_simp [hU₀.ne',(hpos hz _).ne']
        _ ≤ (U^2*triangleKernel m z)/(triangleKernel n z) :=
          div_le_div_of_nonneg_left (by positivity [htri hz m]) (htri hz _) (hc z hz _).1
        _ = _ := by ring
    have heq : d i z/d n z = (d i z/d m z)*(d m z/d n z) := by field_simp [(hpos hz m).ne']
    have hpow := Real.rpow_le_rpow (div_nonneg (hpos hz _).le (hpos hz _).le) hratio (zero_le_one.trans hp)
    rw [Real.mul_rpow (sq_nonneg U) (div_nonneg (htri hz _).le (htri hz _).le)] at hpow
    unfold refinedInverseWeight
    rw [heq, Real.mul_rpow (div_nonneg (hpos hz _).le (hpos hz _).le) (div_nonneg (hpos hz _).le (hpos hz _).le)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (div_nonneg (hpos hz _).le (hpos hz _).le) _))
      (Real.rpow_nonneg (hpos hz _).le _)).trans_eq (by dsimp [W,Q,refinedInverseWeight]; ring)
  have hi := (refined_inverseWeight_continuous (zero_le_one.trans hp) hr hd (fun _ => hpos) i n).integrableOn_compact (μ:=volume) isCompact_Icc
  have hi' := ((hW.mul hQ).integrableOn_compact (μ:=volume) isCompact_Icc).const_mul ((U^2)^p)
  have hsum := setIntegral_mono_on hi hi' measurableSet_Icc hpt
  rw [integral_const_mul] at hsum
  exact (hsum.trans (mul_le_mul_of_nonneg_left hshort (by positivity))).trans_eq (by ring)

/-- The same short inverse bound in the actual slope `t`. -/
theorem refined_short_smoothSlope {a b ρ p r U : ℝ} (ha : 1/2 < a) (hab : a < b) (hb : b ≤ 1)
    (hρ : 0 ≤ ρ) (hp : 1 ≤ p) (hr : 0 ≤ r) (hU : 1 ≤ U) {d : ℕ → ℝ → ℝ}
    (hd : ∀ j, ContinuousOn (d j) (Set.Icc a b))
    (hc : ∀ t ∈ Set.Icc a b, ∀ j, energyIncrement j t ≤ U*d j t ∧ d j t ≤ U*energyIncrement j t)
    (hsp : ∀ e ∈ Set.Ioo (0:ℝ) 1, ∃ C ≥ 0, ∀ z ∈ Set.Icc (a/(1+a)) (b/(1+b)), ∀ n : ℕ,
      IntegrableOn (fun x => ((relativeProfile n z x)⁻¹)^p) (Set.Icc (-1+e) (1-e)) ∧
      (∫ x in Set.Icc (-1+e) (1-e), ((relativeProfile n z x)⁻¹)^p) ≤ C*ρ^n) :
    ∃ C ≥ 0, ∀ i m n : ℕ, i ≤ m → m ≤ n → n ≤ 2*m →
      (∫ t in Set.Ioc a b, refinedInverseWeight d p r i n t) ≤
        C*ρ^(n-m)*(∫ t in Set.Ioc a b, refinedInverseWeight d p r i m t) := by
  obtain ⟨ha',hab',hb'⟩ := compact_slope_endpoints ha hab hb
  let J := Set.Icc (a/(1+a)) (b/(1+b))
  let f (z : ℝ) := z/(1-z)
  let dz (j : ℕ) (z : ℝ) := d j (f z)
  have htop {z : ℝ} (hz : z ∈ J) : 0 < 1-z := by linarith only [hz.2,hb']
  have hmap : MapsTo f J (Set.Icc a b) := by
    intro z hz
    have h₁ := (div_le_iff₀ (show 0 < 1+a by linarith)).mp hz.1
    have h₂ := (le_div_iff₀ (show 0 < 1+b by linarith)).mp hz.2
    exact ⟨(le_div_iff₀ (htop hz)).mpr (by nlinarith only [h₁]),
      (div_le_iff₀ (htop hz)).mpr (by nlinarith only [h₂])⟩
  have hInv (z : ℝ) (hz : z ∈ J) : f z/(1+f z) = z := by
    have h : 0 < 1+f z := by linarith [(hmap hz).1]
    apply (div_eq_iff h.ne').mpr
    dsimp [f]; field_simp [(htop hz).ne']; ring
  have hCont : ContinuousOn f J := continuousOn_id.div (continuousOn_const.sub continuousOn_id)
    (fun _ hz => (htop hz).ne')
  have hdZ (j : ℕ) : ContinuousOn (dz j) J := (hd j).comp hCont hmap
  have hcomp (z : ℝ) (hz : z ∈ J) (j : ℕ) :
      triangleKernel j z ≤ U*dz j z ∧ dz j z ≤ U*triangleKernel j z := by
    have ht := hmap hz
    have h := hc (f z) ht j
    rw [energyIncrement_eq_triangleKernel j (ha.le.trans ht.1) (ht.2.trans hb), hInv z hz] at h
    exact h
  obtain ⟨C,hC,h⟩ := refined_short_smoothKernel ha' hab' hb' hρ hp hr hU hdZ hcomp hsp
  refine ⟨4*C,by positivity,?_⟩
  intro i m n him hmn hnm
  have hd_pos (t : ℝ) (ht : t ∈ Set.Icc a b) (j : ℕ) : 0 < d j t :=
    pos_of_mul_pos_right ((energyIncrement_pos j (ha.trans_le ht.1) (ht.2.trans hb)).trans_le (hc t ht j).1)
      (zero_le_one.trans hU)
  have hdZ_pos (z : ℝ) (hz : z ∈ J) (j : ℕ) : 0 < dz j z := hd_pos (f z) (hmap hz) j
  have hcont (j : ℕ) : ContinuousOn (refinedInverseWeight dz p r i j) J :=
    refined_inverseWeight_continuous (zero_le_one.trans hp) hr hdZ hdZ_pos _ _
  have hnon (j : ℕ) (z : ℝ) (hz : z ∈ J) : 0 ≤ refinedInverseWeight dz p r i j z :=
    refined_inverseWeight_nonneg (fun l => (hdZ_pos z hz l).le) _ _
  have hpoint (j : ℕ) (t : ℝ) (ht : t ∈ Set.Icc a b) :
      refinedInverseWeight dz p r i j (t/(1+t)) = refinedInverseWeight d p r i j t := by
    have hden : 0 < 1+t := by linarith [ht.1]
    have hden' : 0 < 1-t/(1+t) := sub_pos.mpr ((div_lt_one hden).mpr (by linarith))
    have he : f (t/(1+t)) = t := by dsimp [f]; field_simp [hden.ne',hden'.ne'] <;> ring
    simp only [refinedInverseWeight,dz,he]
  rw [← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
    ← setIntegral_congr_fun measurableSet_Icc (hpoint n), ← setIntegral_congr_fun measurableSet_Icc (hpoint m)]
  calc
    _ ≤ 4*(∫ z in J, refinedInverseWeight dz p r i n z) :=
      (compact_slope_integral_compare ha.le hab.le hb (hcont n) (hnon n)).2
    _ ≤ 4*(C*ρ^(n-m)*(∫ z in J, refinedInverseWeight dz p r i m z)) :=
      mul_le_mul_of_nonneg_left (h i m n him hmn hnm) (by norm_num)
    _ ≤ _ := by
      have hcompare := (compact_slope_integral_compare ha.le hab.le hb (hcont m) (hnon m)).1
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcompare (by positivity : 0 ≤ C*ρ^(n-m)))
        (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

end Favard
#print axioms Favard.refined_short_smoothKernel
#print axioms Favard.refined_short_smoothSlope
