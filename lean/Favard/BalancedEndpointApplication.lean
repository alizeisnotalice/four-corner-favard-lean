import Favard.BalancedEndpointRestart
import Favard.BalancedEndpointCaps
import Favard.BalancedHistoryEndpointMoment
import Favard.BalancedInverseInnerCompat

/-! Apply the checked 38-layer schedule to the actual balanced angular estimates. -/
noncomputable section
open Set MeasureTheory Finset
namespace Favard.BalancedSchedule
open TiltedPositiveAngular

set_option maxRecDepth 4096

abbrev EndpointSpatialFifthInput (a b ρ : ℝ) : Prop :=
  ∀ r ∈ Ioo (0:ℝ) 1, ∃ H ≥ 0, ∀ s ∈ Icc (a/(1+a)) (b/(1+b)), ∀ n : ℕ,
    (∫ x in Icc (-1+r) (1-r), (relativeProfile n s x)⁻¹^5) ≤ H*ρ^n

/-- A zone's layer restarts, conditional only on its spatial tests. -/
theorem endpointRuns_of_spatial {a b ρ : ℝ} {z : Zone} {ls : List Layer}
    (ha : 1/2 < a) (hab : a < b) (hb : b ≤ 1) (hz : z = zone1 ∨ z = zone2) (hρ : 1 ≤ ρ)
    (hmesh : endpointMeshWidth a b ≤ 3/128) (hstrip : Icc (normShift a) (normShift b) ⊆ strip)
    (hc : ∀ l ∈ ls, checkLayer laws opponents momentLogs z l = true)
    (hflat : EndpointFlatInput a b z) (hpositive : EndpointPositiveSpatialInput)
    (hfifth : EndpointSpatialFifthInput a b ρ) :
    ∃ H ≥ (0:ℝ), ∃ d : ℕ, ∃ W : ℝ, layerRunInput a b ρ ls d H W := by
  obtain ⟨L,hL,K,hK,A,hA,J,hJ,hActive⟩ := endpointActiveEstimates_of_flat ha hb hz hstrip hflat
  obtain ⟨F,hF,e,hFifth⟩ := history_inverse_moment_of_spatial 5 ha hab.le hb hρ hfifth
  obtain ⟨B,hB,hEarly⟩ := endpointCover_measure ha hab hb hρ hmesh hstrip hActive hF.le hFifth
  obtain ⟨G,hG,d,hGood⟩ := endpointPositive_of_cover ha hab hb hmesh hstrip hK hB hActive hEarly hpositive
  obtain ⟨H,hH,hLate⟩ := endpointLate_of_active ha hab hb hz hstrip hK hJ hActive
  have hchecked (i : Fin ls.length) : checkLayer laws opponents momentLogs z ls[i] = true :=
    hc _ (List.getElem_mem i.isLt)
  choose caps hCap hStages using fun i => checkedLayer_caps (hchecked i)
  let costs (i : Fin ls.length) := archivedCosts z ls[i] (caps i)
  have hvalid (i : Fin ls.length) : (costs i).Valid 192 := archivedCosts_valid (hStages i)
  have hend (i : Fin ls.length) : (costs i).long 192 = (lastLong ls[i]:ℝ)/1000000000 := by
    obtain ⟨_,_,h⟩ := archiveLayer_costs (hchecked i)
    exact h
  let A' := max 1 A
  have hA' : 1 ≤ A' := le_max_left _ _
  let QKey := Fin ls.length × Fin 4 × Bool
  choose C hC hcap using fun q : QKey => endpointCap_of_selected hz (hCap q.1) q.2.1 q.2.2 hA'
  let C' := 1+∑ q, C q
  have hC' : 0 < C' := zero_lt_one.trans_le (le_add_of_nonneg_right (sum_nonneg fun q _ => hC q))
  have hCunif (q : QKey) : C q ≤ C' :=
    (single_le_sum (fun q _ => hC q) (mem_univ q)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨G+H,add_nonneg hG hH,max d 3,?_⟩
  apply endpointLayerRunInput_of_pointwise costs ha hb hL hC' zero_le_one hvalid hend (W₀:=1)
  intro n w hw
  have hw' : 0 < w := zero_lt_one.trans_le hw
  obtain ⟨E,hE,hgoodE⟩ := hLate n w
  choose V hV hgoodV using fun i : Fin ls.length => hGood n ls[i].left w hw'
  refine ⟨fun i => V i ∪ E,?_ ,?_⟩
  · intro i
    have hbase : 1 ≤ (n:ℝ)+1 := by linarith only [Nat.cast_nonneg (α:=ℝ) n]
    have h₁ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase (le_max_left d 3)) hG) (Real.exp_pos (-w)).le
    have h₂ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase (le_max_right d 3)) hH) (Real.exp_pos (-w)).le
    exact (measureReal_union_le _ _).trans ((add_le_add ((hV i).trans h₁) (hE.trans h₂)).trans_eq (by ring))
  · intro i t ht hbad hlo _
    have htV : t ∉ V i := fun h => hbad (Or.inl h)
    have htE : t ∉ E := fun h => hbad (Or.inr h)
    have htc := Ioc_subset_Icc_self ht
    have hpos := hgoodV i t ⟨ht,hlo⟩ htV
    have hinc := hgoodE t htE
    have hdet (P : List ℤ) (hP : shortPrefix 192 P) (j : Fin 4) (k : ℕ) :
        historyR P (endpointOpp j) k t ≤ A'*Real.exp (endpointNu z j*k) :=
      (hActive.upper P hP j k htc).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    have hOpp (j : Fin 4) (side : Bool) (P : List ℤ) (k : ℕ) (hP : shortPrefix 192 P)
        (hm : (1033/1000:ℝ)*w ≤ P.length) (hn : P.length+k ≤ n) (hmode : k ≤ P.length ∨ side = true) :
        historyR P (endpointOpp j) k t ≤ C'*Real.exp ((endpointCap (caps i) j side:ℝ)/Q*w) := by
      let q : QKey := (i,j,side)
      have hp : 0 < P.length := by
        have hp' := (mul_pos (by norm_num : 0 < (1033/1000:ℝ)) hw').trans_le hm
        exact Nat.cast_pos.mp hp'
      have hj : prefixIndex n w ≤ P.length := (min_le_right _ _).trans (Nat.ceil_le.mpr hm)
      have h := hcap q n w t hw'.le hdet hpos hinc P k hP hp hj hm hn hmode
      exact h.trans (mul_le_mul_of_nonneg_right (hCunif q) (Real.exp_pos _).le)
    constructor
    · exact fun P k hP _ _ => hActive.lower P hP k htc
    · intro j hj P k hP hm hn hk
      simpa only [historyIncrement,one_mul,costs,archivedCosts,endpointGridDecay] using hinc.1 j hj P k hP hn hk
    · intro j hj hj₀ P k hP hm hn hk
      let g : Fin 4 := ⟨(archivedStage ls[i] j).shortOpp,(endpointOpp_lt_of_stages (hStages i) hj hj₀).1⟩
      exact hOpp g false P k hP hm hn (Or.inl hk)
    · intro j hj hj₀ P k hP hm hn
      let g : Fin 4 := ⟨(archivedStage ls[i] j).longOpp,(endpointOpp_lt_of_stages (hStages i) hj hj₀).2⟩
      exact hOpp g true P k (originalPrefix_short _ hP) hm hn (Or.inr rfl)

/-- The balanced endpoint history moment, with three finite spatial families as inputs. -/
theorem balancedEndpoint_moment_of_spatial_certificates
    (hflat₁ : EndpointFlatInput (12287/12289) 1 zone1)
    (hflat₂ : EndpointFlatInput (138221/138259) (12287/12289) zone2)
    (hpositive : EndpointPositiveSpatialInput)
    (hfifth₂ : EndpointSpatialFifthInput (138221/138259) (12287/12289) (265930/100000)) :
    delayedHistoryMomentInput (138221/138259) 1 := by
  have hfifth₁ : EndpointSpatialFifthInput (12287/12289) 1 (366947/100000) := by
    have h₁ : ((12287:ℝ)/12289)/(1+12287/12289) = 12287/24576 := by norm_num
    have h₂ : (1:ℝ)/(1+1) = 1/2 := by norm_num
    unfold EndpointSpatialFifthInput
    rw [h₁,h₂]
    exact balancedSpatialFifthZone1
  have hstrip₁ : Icc (normShift (12287/12289)) (normShift 1) ⊆ strip := by
    apply Set.Icc_subset_Icc <;> norm_num [strip,normShift]
  have hstrip₂ : Icc (normShift (138221/138259)) (normShift (12287/12289)) ⊆ strip := by
    apply Set.Icc_subset_Icc <;> norm_num [strip,normShift]
  obtain ⟨H₁,hH₁,d₁,W₁,hr₁⟩ := endpointRuns_of_spatial (by norm_num) (by norm_num) le_rfl (Or.inl rfl)
    (by norm_num) (by norm_num [endpointMeshWidth,normShift]) hstrip₁ zone1_checked hflat₁ hpositive hfifth₁
  obtain ⟨H₂,hH₂,d₂,W₂,hr₂⟩ := endpointRuns_of_spatial (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl)
    (by norm_num) (by norm_num [endpointMeshWidth,normShift]) hstrip₂ zone2_checked hflat₂ hpositive hfifth₂
  have h₂ : ((138221:ℝ)/138259)/(1+138221/138259) = 138221/276480 := by norm_num
  have h₃ : ((12287:ℝ)/12289)/(1+12287/12289) = 12287/24576 := by norm_num
  unfold EndpointSpatialFifthInput at hfifth₂
  rw [h₂,h₃] at hfifth₂
  exact balanced_endpoint_moment hH₁ hH₂ balancedSpatialFifthZone1 hfifth₂ hr₁ hr₂

end Favard.BalancedSchedule
