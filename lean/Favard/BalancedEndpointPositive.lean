import Favard.BalancedEndpointEarly
import Favard.BalancedHistoryLogs

/-! First and archived higher moments on the balanced endpoint history layers. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard.BalancedSchedule
open TiltedPositiveAngular

abbrev endpointMomentRate (h : Fin 3) (r : Fin 9) : ℝ := ((momentMillionths[h.val]!)[r.val]! : ℝ)/1000000
abbrev endpointMomentLaw (h : Fin 3) : ℤ := -(magnitude h.val:ℤ)

def EndpointPositiveSpatialInput : Prop :=
  ∀ (h : Fin 3) (r : Fin 9), ∃ C ≥ 0, SpatialMoment (endpointMomentLaw h) (r.val+4) C (endpointMomentRate h r)

abbrev EndpointMomentTrial := Fin 4 ⊕ (Fin 3 × Fin 9)
def EndpointMomentTrial.law : EndpointMomentTrial → ℤ
  | Sum.inl h => endpointOpp h
  | Sum.inr (h,_) => endpointMomentLaw h
def EndpointMomentTrial.order : EndpointMomentTrial → ℕ
  | Sum.inl _ => 1
  | Sum.inr (_,r) => r.val+4
def EndpointMomentTrial.rate : EndpointMomentTrial → ℝ
  | Sum.inl _ => 1
  | Sum.inr (h,r) => endpointMomentRate h r

theorem EndpointMomentTrial.order_pos (q : EndpointMomentTrial) : 0 < q.order := by
  cases q <;> simp [EndpointMomentTrial.order]

theorem EndpointMomentTrial.rate_pos (q : EndpointMomentTrial) : 0 < q.rate := by
  rcases q with h|⟨h,r⟩
  · exact zero_lt_one
  · have hnum : (0:ℕ) < (momentMillionths[h.val]!)[r.val]! := by fin_cases h <;> fin_cases r <;> decide +kernel
    exact div_pos (Nat.cast_pos.mpr hnum) (by norm_num)

theorem endpoint_trial_spatial (hsp : EndpointPositiveSpatialInput) (q : EndpointMomentTrial) :
    ∃ C ≥ 0, SpatialMoment q.law q.order C q.rate := by
  rcases q with h|⟨h,r⟩
  · exact ⟨2,by norm_num,spatialMoment_first (endpointOpp h)⟩
  · exact hsp h r

def endpointPositiveBad (a b ρ : ℝ) (n s : ℕ) (w : ℝ) (P : List ℤ) (k : ℕ) (q : EndpointMomentTrial) : Set ℝ :=
  {t ∈ endpointEarlyEvent a b ρ n w s |
    Real.exp ((1-(s:ℝ)/1000000)*w/(q.order:ℝ)+(Real.log q.rate/(q.order:ℝ))*k) < historyR P q.law k t}

private theorem endpointRU_cover_markov (h : ℤ)
    {r : ℕ} (hr : 0 < r) {C ρ c₀ : ℝ}
    (hm : SpatialMoment h r C ρ) (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hc₀ : 0 < c₀) :
    ∃ N : ℕ, ∀ {ι : Type} [Fintype ι], ∀ (a c : ι → ℝ) (P : List ℤ) (b : ℕ) (K A s w v : ℝ),
      0 < P.length → (∀ i, c₀ ≤ c i) → (∀ i, c i ≤ 1/2) →
      (∀ i, meshBin (a i) (c i) P.length 0 ⊆ strip) →
      Pairwise (fun i j => Disjoint (meshBin (a i) (c i) P.length 0)
        (meshBin (a j) (c j) P.length 0)) → 0 ≤ K → 0 ≤ A →
      (∀ i, ∀ u ∈ meshBin (a i) (c i) P.length 0,
        activeMass (meshBin (a i) (c i) P.length 0) P ≤ K*(4*historyDU P u)) →
      volume.real (⋃ i, meshBin (a i) (c i) P.length 0) ≤ A*Real.exp (-s*w) →
      ρ ≤ Real.exp (v*r) →
      volume.real {u ∈ ⋃ i, meshBin (a i) (c i) P.length 0 |
          Real.exp ((1-s)*w/r+v*b) < historyRU P h b u} ≤
        A*K^r*((b:ℝ)+1)^N*Real.exp (-w) := by
  obtain ⟨N,hN⟩ := historyRU_moment_on_bin h hr hm hC hρ hc₀
  refine ⟨N,?_⟩
  intro ι inst a c P b K A s w v hP hc hc' hstrip hdisj hK hA hnorm hsize hrate
  let S (i : ι) := meshBin (a i) (c i) P.length 0
  let T := ⋃ i, S i
  let F := historyRU P h b
  let μ := volume.restrict T
  let G := {u | Real.exp ((1-s)*w/r+v*b) < F u}
  have hT : T ⊆ strip := iUnion_subset hstrip
  have hTmeas : MeasurableSet T := MeasurableSet.iUnion (fun _ => measurableSet_Ioc)
  have hμ : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
        exact (measure_mono hT).trans_lt isCompact_Icc.measure_lt_top⟩
  obtain ⟨hI,hB⟩ := historyRU_moment_on_cover P h
    (S := S) (fun _ => measurableSet_Ioc) hdisj hstrip
    (fun i => hN (a i) (c i) P b K hP (hc i) (hc' i) (hstrip i) hK (hnorm i))
  have hB' : (∫ u, F u^r ∂μ) ≤
      (A*K^r*((b:ℝ)+1)^N)*Real.exp (-s*w+v*r*b) := by
    have hpow := pow_le_pow_left₀ hρ hrate b
    have hmul : 0 ≤ K^r * ((b:ℝ)+1)^N := by positivity
    calc
      _ ≤ volume.real T * K^r * ((b:ℝ)+1)^N * ρ^b := hB
      _ = volume.real T * (K^r * ((b:ℝ)+1)^N) * ρ^b := by ring
      _ ≤ (A*Real.exp (-s*w)) * (K^r * ((b:ℝ)+1)^N) * (Real.exp (v*r))^b :=
        mul_le_mul (mul_le_mul_of_nonneg_right hsize hmul) hpow (pow_nonneg hρ _)
          (by positivity)
      _ = _ := by rw [Real.exp_add, mul_comm (v*r) (b:ℝ), Real.exp_nat_mul]; ring
  have hMarkov := balancedHistory_conditional_markov (μ := μ) (F := F)
    (s := s) (w := w) (v := v) (b := (b:ℝ)) hr (historyRU_nonneg P h b) hI hB'
  change volume.real (T ∩ G) ≤ _
  rw [Set.inter_comm T G, ← measureReal_restrict_apply' hTmeas]
  exact hMarkov

private theorem endpoint_trial_bad_bound {a b ρ L K A J B : ℝ} {z : Zone} {e : ℕ}
    (ha : 1/2 < a) (hab : a < b) (hb : b ≤ 1) (hc : endpointMeshWidth a b ≤ 3/128)
    (hstrip : Icc (normShift a) (normShift b) ⊆ strip)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hActive : EndpointActiveEstimates a b z L K A J)
    (hEarly : ∀ (n : ℕ) (w : ℝ), 0 < w → ∀ s : ℕ,
      volume.real (endpointCover a b ρ n w s) ≤ B*((n:ℝ)+1)^e*Real.exp (-((s:ℝ)/1000000)*w))
    (hsp : EndpointPositiveSpatialInput) (q : EndpointMomentTrial) :
    ∃ C ≥ (0:ℝ), ∃ d : ℕ, ∀ (n s : ℕ) (w : ℝ), 0 < w →
      ∀ (P : List ℤ) (k : ℕ), shortPrefix 192 P → 0 < P.length → prefixIndex n w ≤ P.length → k ≤ n →
      (endpointMeasure a b).real (endpointPositiveBad a b ρ n s w P k q) ≤ C*((n:ℝ)+1)^d*Real.exp (-w) := by
  have ha₀ : 0 ≤ a := (by norm_num : (0:ℝ) ≤ 1/2).trans ha.le
  let c := endpointMeshWidth a b
  have hc₀ : 0 < c := endpoint_mesh_pos ha₀ hab
  obtain ⟨D,hD,hm⟩ := endpoint_trial_spatial hsp q
  obtain ⟨d,hmarkov⟩ := endpointRU_cover_markov q.law q.order_pos hm hD q.rate_pos.le hc₀
  refine ⟨2*B*K^q.order,by positivity,e+d,?_⟩
  intro n s w hw P k hP hP₀ hj hk
  let j := prefixIndex n w
  let S := endpointCover a b ρ n w s
  let ι := (endpointSelected a b ρ n w s)
  let a' (i : ι) := normShift a+(i.val.val:ℝ)*meshWidth c j
  have hBin (i : ι) : meshBin (a' i) c j 0 = endpointBin a b j i.val := meshBin_rebase _ _ _ _
  have hDisj : Pairwise (fun i j' : ι => Disjoint (meshBin (a' i) c j 0) (meshBin (a' j') c j 0)) := by
    intro i i' hin
    rw [hBin,hBin]
    exact meshBin_disjoint hc₀ j (fun h => hin (Subtype.ext (Fin.ext h)))
  let v := P.length-j
  have hv : j+v=P.length := Nat.add_sub_of_le hj
  obtain ⟨X,hX,hXD,hXE⟩ := meshCover_refine a' (fun _ : ι => c) j v (fun _ => hc₀) hDisj
  simp only [hv] at hX hXD hXE
  have hBxn (i : ι × Fin (4^v)) : meshBin (X i) c P.length 0 ⊆ Icc (normShift a) (normShift b) := by
    have h := hX i
    rw [hBin] at h
    exact h.trans ((endpointBin_subset ha₀ hab i.1.val).trans Ioc_subset_Icc_self)
  have hUnion : (⋃ i, meshBin (X i) c P.length 0) = S := by simpa only [hBin,S] using hXE
  let α := (s:ℝ)/1000000
  let V := Real.log q.rate/(q.order:ℝ)
  let T := Real.exp ((1-α)*w/(q.order:ℝ)+V*k)
  have hExp : q.rate ≤ Real.exp (V*q.order) := by
    rw [show V*q.order = Real.log q.rate by dsimp [V]; field_simp [Nat.cast_ne_zero.mpr q.order_pos.ne'],
      Real.exp_log q.rate_pos]
  have hmark := hmarkov X (fun _ => c) P k K (B*((n:ℝ)+1)^e) α w V hP₀ (fun _ => le_rfl)
    (fun _ => hc.trans (by norm_num)) (fun i => (hBxn i).trans hstrip) hXD hK (by positivity)
    (fun i u hu => hActive.active P hP (hBxn i) (endpointBin_diam hc₀ hc _ _) u hu)
    (by rw [hUnion]; exact hEarly n w hw s) hExp
  change volume.real {u ∈ ⋃ i, meshBin (X i) c P.length 0 | T < historyRU P q.law k u} ≤ _ at hmark
  rw [hUnion] at hmark
  have hsub : endpointPositiveBad a b ρ n s w P k q ⊆ {t | normShift t ∈ S ∧ T < historyR P q.law k t} := by
    intro t ht
    exact ⟨endpointCover_covers ha₀ hab hb n w s ⟨t,ht.1,rfl⟩,ht.2⟩
  have hchart := historyR_actual_bad_le P q.law k T
    ((endpointCover_subset (ρ:=ρ) ha₀ hab n w s).trans (Ioc_subset_Icc_self.trans hstrip))
    (show Ioc a b ⊆ Icc (1/2:ℝ) 1 from fun t ht => ⟨(ha.trans ht.1).le,ht.2.trans hb⟩) measurableSet_Ioc
  have hpoly : ((k:ℝ)+1)^d ≤ ((n:ℝ)+1)^d := by
    have h := (Nat.cast_le.mpr hk : (k:ℝ) ≤ n)
    exact pow_le_pow_left₀ (by positivity) (by linarith only [h]) _
  calc
    _ ≤ 2*volume.real {u ∈ S | T < historyRU P q.law k u} :=
      (measureReal_mono hsub (measure_ne_top _ _)).trans hchart
    _ ≤ 2*((B*((n:ℝ)+1)^e)*K^q.order*((k:ℝ)+1)^d*Real.exp (-w)) :=
      mul_le_mul_of_nonneg_left hmark (by norm_num)
    _ ≤ (2*B*K^q.order)*((n:ℝ)+1)^(e+d)*Real.exp (-w) := by
      rw [pow_add]
      nlinarith only [mul_le_mul_of_nonneg_left hpoly
        (show 0 ≤ 2*B*((n:ℝ)+1)^e*K^q.order*Real.exp (-w) by positivity)]

private abbrev EndpointPositiveKey (n : ℕ) := Fin (n+1) × Fin (n+1) × Fin 193 × Fin (n+1) × EndpointMomentTrial

private def EndpointPositiveKey.prefix {n : ℕ} (j : EndpointPositiveKey n) : List ℤ :=
  List.replicate j.1 192 ++ List.replicate j.2.1 (j.2.2.1.val:ℤ)
private abbrev EndpointPositiveKey.length {n : ℕ} (j : EndpointPositiveKey n) : ℕ := j.2.2.2.1.val
private abbrev EndpointPositiveKey.trial {n : ℕ} (j : EndpointPositiveKey n) : EndpointMomentTrial := j.2.2.2.2

def EndpointPositiveGood (n s : ℕ) (w t : ℝ) : Prop :=
  ∀ (P : List ℤ), shortPrefix 192 P → 0 < P.length → prefixIndex n w ≤ P.length →
    ∀ k, P.length+k ≤ n → ∀ (q : EndpointMomentTrial), historyR P q.law k t ≤
      Real.exp ((1-(s:ℝ)/1000000)*w/(q.order:ℝ)+(Real.log q.rate/(q.order:ℝ))*k)

theorem endpointPositive_of_cover {a b ρ L K A J B : ℝ} {z : Zone} {e : ℕ}
    (ha : 1/2 < a) (hab : a < b) (hb : b ≤ 1) (hc : endpointMeshWidth a b ≤ 3/128)
    (hstrip : Icc (normShift a) (normShift b) ⊆ strip)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hActive : EndpointActiveEstimates a b z L K A J)
    (hEarly : ∀ (n : ℕ) (w : ℝ), 0 < w → ∀ s : ℕ,
      volume.real (endpointCover a b ρ n w s) ≤ B*((n:ℝ)+1)^e*Real.exp (-((s:ℝ)/1000000)*w))
    (hsp : EndpointPositiveSpatialInput) :
    ∃ C ≥ (0:ℝ), ∃ d : ℕ, ∀ n s : ℕ, ∀ w > (0:ℝ), ∃ bad : Set ℝ,
      (endpointMeasure a b).real bad ≤ C*((n:ℝ)+1)^d*Real.exp (-w) ∧
      ∀ t ∈ endpointEarlyEvent a b ρ n w s, t ∉ bad → EndpointPositiveGood n s w t := by
  choose C hC d H using endpoint_trial_bad_bound ha hab hb hc hstrip hK hB hActive hEarly hsp
  let B' := ∑ q, C q
  let d' := univ.sup d
  have hB' : 0 ≤ B' := sum_nonneg fun q _ => hC q
  refine ⟨5983*B',by positivity,d'+3,?_⟩
  intro n s w hw
  let j := prefixIndex n w
  let bad (i : EndpointPositiveKey n) :=
    if 0 < i.prefix.length ∧ j ≤ i.prefix.length then
      endpointPositiveBad a b ρ n s w i.prefix i.length i.trial else ∅
  have hsingle (i : EndpointPositiveKey n) :
      (endpointMeasure a b).real (bad i) ≤ B'*((n:ℝ)+1)^d'*Real.exp (-w) := by
    unfold bad
    split_ifs with hi
    · have hp : shortPrefix 192 i.prefix := ⟨i.1,i.2.1,i.2.2.1,Nat.le_of_lt_succ i.2.2.1.isLt,rfl⟩
      have hh := H i.trial n s w hw i.prefix i.length hp hi.1 hi.2 (Nat.le_of_lt_succ i.2.2.2.1.isLt)
      exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul
        (single_le_sum (fun q _ => hC q) (mem_univ i.trial))
        (pow_le_pow_right₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) n]) (Finset.le_sup (f:=d) (mem_univ i.trial)))
        (by positivity) hB') (Real.exp_pos _).le)
    · rw [measureReal_empty]
      positivity
  refine ⟨⋃ i, bad i, ?_,?_⟩
  · apply (measureReal_iUnion_fintype_le bad).trans
    calc
      _ ≤ ∑ _ : EndpointPositiveKey n, B'*((n:ℝ)+1)^d'*Real.exp (-w) := sum_le_sum fun q _ => hsingle q
      _ = _ := by
        simp only [sum_const,card_univ,EndpointPositiveKey,EndpointMomentTrial,Fintype.card_prod,
          Fintype.card_fin,Fintype.card_sum,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,pow_add]
        ring
  · intro t ht hout P hP hP₀ hj k hk q
    obtain ⟨a',b',i,hi,rfl⟩ := hP
    have hk' : a'+b'+k ≤ n := by simpa using hk
    let key : EndpointPositiveKey n := (⟨a',by omega⟩,⟨b',by omega⟩,⟨i,by omega⟩,⟨k,by omega⟩,q)
    apply le_of_not_gt
    intro h
    apply hout
    refine mem_iUnion.mpr ⟨key,?_⟩
    have hkey : 0 < key.prefix.length ∧ j ≤ key.prefix.length := ⟨hP₀,hj⟩
    change t ∈ (if 0 < key.prefix.length ∧ j ≤ key.prefix.length then _ else ∅)
    rw [ite_eq_left hkey]
    exact ⟨ht,h⟩

end Favard.BalancedSchedule
