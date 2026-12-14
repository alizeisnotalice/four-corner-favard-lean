import Favard.BalancedHistoryFirstCellMass
import Favard.BalancedHistoryReblockedMass
import Favard.BalancedHistoryLawTable
import Favard.BalancedEndpointPointwise
import Favard.TiltedPositiveAngularMoment

/-! Uniform bounds obtained from the spatial tests on an endpoint zone. -/
noncomputable section
set_option maxRecDepth 4096
open Set
namespace Favard.BalancedSchedule
open TiltedPositiveAngular

abbrev endpointEta (z : Zone) : ℝ := (z.eta:ℝ)/Q
abbrev endpointOpp (i : Fin 4) : ℤ := -(magnitude i.val:ℤ)
abbrev endpointNu (z : Zone) (i : Fin 4) : ℝ := (upperNu z i.val:ℝ)/Q
abbrev endpointOppDecay (i : Fin 4) : ℝ := (opponents[i.val]!.d:ℝ)/Q
abbrev endpointGridDecay (i : ℕ) : ℝ := (laws[i]!.d:ℝ)/Q

/-- Spatial lower and upper flat tests on the full closed zone. -/
def EndpointFlatInput (a b : ℝ) (z : Zone) : Prop :=
  ∃ τ σ B : ℝ, 0 < τ ∧ 0 < σ ∧ 0 ≤ B ∧
    (∀ U ∈ Icc (normShift a) (normShift b), ∃ g, FlatLowerTest U (endpointEta z) τ σ g) ∧
    ∀ U ∈ Icc (normShift a) (normShift b), ∀ (k : ℕ) (x : ℝ),
      run U (List.replicate k 0) tent x ≤ B*Real.exp (endpointEta z*k)

def EndpointBinBound (m : ℕ) (S : Set ℝ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, |u-v| ≤ 3/(128*(4:ℝ)^m)

theorem EndpointBinBound.monoDepth {m l : ℕ} {S : Set ℝ} (h : EndpointBinBound m S) (hl : l ≤ m) :
    EndpointBinBound l S := by
  intro u hu v hv
  apply (h u hu v hv).trans
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hl) (by norm_num)

theorem endpoint_shortPrefix_range {P : List ℤ} (hP : shortPrefix 192 P) :
    ∀ h ∈ P, 0 ≤ h ∧ h ≤ 192 := by
  obtain ⟨j,k,i,hi,rfl⟩ := hP
  intro h hh
  rcases List.mem_append.mp hh with hh | hh
  · rw [List.eq_of_mem_replicate hh]
    norm_num
  · rw [List.eq_of_mem_replicate hh]
    exact ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr hi⟩

private theorem endpointEta_lt {z : Zone} (hz : z = zone1 ∨ z = zone2) : Real.exp (endpointEta z)/2 < 1 := by
  have hel : endpointEta z < Real.log 2 := by
    refine (show endpointEta z < 0.6931471803 from ?_).trans Real.log_two_gt_d9
    rcases hz with rfl|rfl <;> norm_num [endpointEta,Q,zone1,zone2]
  have he := Real.exp_lt_exp.mpr hel
  rw [Real.exp_log (by norm_num : (0:ℝ) < 2)] at he
  linarith only [he]

private theorem endpoint_run_upper {a b : ℝ} {z : Zone} {Cf : ℝ}
    (hCf : 0 ≤ Cf)
    (hflat : ∀ U ∈ Icc (normShift a) (normShift b), ∀ (k : ℕ) (x : ℝ),
      run U (List.replicate k 0) tent x ≤ Cf*Real.exp (endpointEta z*k))
    (hstrip : Icc (normShift a) (normShift b) ⊆ strip) :
    ∃ C ≥ 0, ∀ U ∈ Icc (normShift a) (normShift b), ∀ (i : Fin 4) (k : ℕ) (x : ℝ),
      run U (List.replicate k (endpointOpp i)) tent x ≤ C*Real.exp (endpointNu z i*k) := by
  refine ⟨Cf+4294967296,by positivity,?_⟩
  intro U hU i k x
  let δ := 3/2-U
  have hδ : δ ∈ Icc (0:ℝ) (19/92160) := by
    have h := hstrip hU
    exact ⟨by dsimp [δ]; linarith only [h.2], by dsimp [δ]; linarith only [h.1]⟩
  have H := balanced_run_negative_upper hδ k x
  rw [show (3:ℝ)/2-δ = U by dsimp [δ]; ring] at H
  fin_cases i
  · have hh := H.1
    norm_num [endpointOpp,endpointNu,upperNu,magnitude,Q] at hh ⊢
    exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCf) (Real.exp_pos _).le)
  · have hh := H.2.1
    norm_num [endpointOpp,endpointNu,upperNu,magnitude,Q] at hh ⊢
    exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCf) (Real.exp_pos _).le)
  · have hh := H.2.2
    norm_num [endpointOpp,endpointNu,upperNu,magnitude,Q] at hh ⊢
    exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCf) (Real.exp_pos _).le)
  · change _ ≤ _
    norm_num [endpointOpp,endpointNu,upperNu,magnitude]
    exact (hflat U hU k x).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

/-- The four comparisons needed by the endpoint argument, with uniform constants. -/
structure EndpointActiveEstimates (a b : ℝ) (z : Zone) (L K A J : ℝ) : Prop where
  lower : ∀ P : List ℤ, shortPrefix 192 P → ∀ (k : ℕ) {t : ℝ}, t ∈ Icc a b →
    L*Real.exp (-endpointEta z*k) ≤ historyR P 0 k t
  active : ∀ P : List ℤ, shortPrefix 192 P → ∀ {S : Set ℝ},
    S ⊆ Icc (normShift a) (normShift b) → EndpointBinBound P.length S → ∀ U ∈ S,
    activeMass S P ≤ K*(4*historyDU P U)
  upper : ∀ P : List ℤ, shortPrefix 192 P → ∀ (i : Fin 4) (k : ℕ) {t : ℝ}, t ∈ Icc a b →
    historyR P (endpointOpp i) k t ≤ A*Real.exp (endpointNu z i*k)
  reblocked : ∀ P : List ℤ, shortPrefix 192 P → ∀ (i : Fin 4) (k : ℕ) {S : Set ℝ},
    S ⊆ Icc (normShift a) (normShift b) → EndpointBinBound (P.length+k) S → ∀ U ∈ S,
    activeMass S (P++List.replicate k (endpointOpp i)) ≤ J*Real.exp (endpointNu z i*k)*historyDU P U

theorem endpointNormShift_mono : MonotoneOn normShift (Ici (0:ℝ)) := by
  intro x hx y hy hxy
  unfold normShift
  refine (div_le_div_iff₀ (by linarith only [show 0 ≤ x from hx]) (by linarith only [show 0 ≤ y from hy])).2 ?_
  nlinarith only [hxy]

theorem endpoint_normShift_mem {a b t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc a b) :
    normShift t ∈ Icc (normShift a) (normShift b) :=
  ⟨endpointNormShift_mono ha (ha.trans ht.1) ht.1,
    endpointNormShift_mono (ha.trans ht.1) (ha.trans (ht.1.trans ht.2)) ht.2⟩

theorem endpointActiveEstimates_of_flat {a b : ℝ} {z : Zone}
    (ha : 1/2 < a) (hb : b ≤ 1) (hz : z = zone1 ∨ z = zone2)
    (hstrip : Icc (normShift a) (normShift b) ⊆ strip) (hflat : EndpointFlatInput a b z) :
    ∃ L > 0, ∃ K ≥ 0, ∃ A ≥ 0, ∃ J ≥ 0, EndpointActiveEstimates a b z L K A J := by
  obtain ⟨τ,σ,B,hτ,hσ,hB,hlo,hup⟩ := hflat
  obtain ⟨C,hC,hCrun⟩ := endpoint_run_upper hB hup hstrip
  let η := endpointEta z
  let m := balancedExtremeMin
  let H := (1-Real.exp η/2)*τ*σ
  let V := 1+8/m
  let K := V/H
  let A := C*V/H
  let R (i : Fin 4) : ℝ := (64/3)*V*A/(1-extremeWeight (endpointOpp i))
  let J := 4*K+∑ i, R i
  have hη : Real.exp η/2 < 1 := endpointEta_lt hz
  have hm : 0 < m := balancedExtremeMin_pos
  have hH : 0 < H := mul_pos (mul_pos (sub_pos.mpr hη) hτ) hσ
  have hV : 0 < V := by dsimp [V]; positivity
  have hK : 0 ≤ K := (div_pos hV hH).le
  have hA : 0 ≤ A := div_nonneg (mul_nonneg hC hV.le) hH.le
  have hopen (i : Fin 4) : -192 ≤ endpointOpp i ∧ endpointOpp i ≤ 192 := by
    fin_cases i <;> norm_num [endpointOpp,magnitude]
  have hR (i : Fin 4) : 0 ≤ R i := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hV.le) hA)
    (sub_nonneg.mpr (tilt_extreme_lt_one (hopen i).1).le)
  have hJ : 0 ≤ J := add_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hR i)
  have hmins (P : List ℤ) (hP : shortPrefix 192 P) : ∀ h ∈ P, m ≤ extremeWeight h := by
    intro h hh
    have hq := endpoint_shortPrefix_range hP h hh
    exact balancedExtremeMin_le (by omega) hq.2
  have hPnon (P : List ℤ) (hP : shortPrefix 192 P) : ∀ h ∈ P, 0 ≤ h :=
    fun h hh => (endpoint_shortPrefix_range hP h hh).1
  have hsingle {U : ℝ} (hU : U ∈ Icc (normShift a) (normShift b)) :
      {U} ⊆ strip := singleton_subset_iff.mpr (hstrip hU)
  have hdiam (U : ℝ) (m : ℕ) : EndpointBinBound m {U} := by
    intro x hx y hy
    simp only [mem_singleton_iff.mp hx,mem_singleton_iff.mp hy,sub_self,abs_zero]
    positivity
  have hDU (P : List ℤ) {U : ℝ} (hU : U ∈ Icc (normShift a) (normShift b)) : 0 < historyDU P U :=
    historyDU_pos P (hstrip hU)
  have hUpperU (P : List ℤ) (hP : shortPrefix 192 P) (i : Fin 4) (k : ℕ)
      {U : ℝ} (hU : U ∈ Icc (normShift a) (normShift b)) :
      historyRU P (endpointOpp i) k U ≤ A*Real.exp (endpointNu z i*k) := by
    obtain ⟨g,hg⟩ := hlo U hU
    exact historyRU_upper P k (endpointOpp i) (hS:=hsingle hU) (mem_singleton U) (hdiam _ _) hg hη
      hm (hPnon P hP) (hmins P hP) (hDU P hU) hC (hCrun U hU i k)
  refine ⟨H/V,div_pos hH hV,K,hK,A,hA,J,hJ,?_⟩
  constructor
  · intro P hP k t ht
    have hU := endpoint_normShift_mem ((by norm_num : (0:ℝ) ≤ 1/2).trans ha.le) ht
    obtain ⟨g,hg⟩ := hlo _ hU
    rw [← historyRU_normShift]
    exact historyRU_flat_lower P k (hS:=hsingle hU) (mem_singleton _) (hdiam _ _) hg hη hm
      (hPnon P hP) (hmins P hP) (hDU P hU)
  · intro P hP S hS hd U hU
    obtain ⟨g,hg⟩ := hlo U (hS hU)
    have hh := (activeMass_flat_comparison P 0 (hS.trans hstrip) hU hd hg hη hm (hPnon P hP) (hmins P hP)).2
    simp only [Nat.cast_zero,mul_zero,Real.exp_zero,mul_one,List.replicate_zero,List.append_nil] at hh
    exact hh.trans_eq (by dsimp [K,V,H,m]; ring)
  · intro P hP i k t ht
    rw [← historyRU_normShift]
    exact hUpperU P hP i k (endpoint_normShift_mem ((by norm_num : (0:ℝ) ≤ 1/2).trans ha.le) ht)
  · intro P hP i k S hS hd U hU
    obtain ⟨g,hg⟩ := hlo U (hS hU)
    have hn := (opponent_positive_decay hz i).1.le
    have hm' := balancedExtremeMin_le (hopen i).1 (hopen i).2
    have hi (j : ℕ) (_ : j ≤ k) : historyDU (P++List.replicate j (endpointOpp i)) U ≤
        A*Real.exp (endpointNu z i*j)*historyDU P U :=
      (div_le_iff₀ (hDU P (hS hU))).mp (hUpperU P hP i j (hS hU))
    have hh := activeMass_reblocked_le P k (endpointOpp i) (hS.trans hstrip) hU hd hg hη hm
      (hPnon P hP) (hmins P hP) hm' (hopen i).1 hA hn hi
    refine hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      (historyDU_nonneg _ _))
    have hsum : R i ≤ ∑ j, R j := Finset.single_le_sum (fun j _ => hR j) (Finset.mem_univ i)
    have hf := add_le_add_right hsum (4*K)
    exact (show 4*V/H+R i = 4*K+R i by dsimp [K]; ring).le.trans hf

end Favard.BalancedSchedule
