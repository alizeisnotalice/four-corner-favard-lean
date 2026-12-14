import Favard.BalancedEndpointFlat
import Favard.BalancedHistoryLayerCover
import Favard.BalancedHistoryMoment
import Favard.TiltedPositiveAngularChart
import Favard.TiltedPositiveAngularCover

/-! History layers and their full-bin covers in the normalized endpoint angle. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard.BalancedSchedule
open TiltedPositiveAngular

abbrev endpointMeshStart (a : ℝ) : ℝ := normShift a
abbrev endpointMeshWidth (a b : ℝ) : ℝ := normShift b-normShift a
abbrev endpointBin (a b : ℝ) (n i : ℕ) : Set ℝ := meshBin (endpointMeshStart a) (endpointMeshWidth a b) n i
abbrev endpointMeasure (a b : ℝ) : Measure ℝ := volume.restrict (Ioc a b)

instance endpointMeasure_finite (a b : ℝ) : IsFiniteMeasure (endpointMeasure a b) where
  measure_univ_lt_top := by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact isCompact_Icc.measure_lt_top.trans_le' (measure_mono Ioc_subset_Icc_self)

theorem normShift_strictMonoOn_nonneg : StrictMonoOn normShift (Ici (0:ℝ)) := by
  intro x hx y hy hxy
  unfold normShift
  apply (div_lt_div_iff₀ (by linarith only [show 0 ≤ x from hx])
    (by linarith only [show 0 ≤ y from hy])).2
  nlinarith only [hxy]

theorem endpoint_mesh_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : 0 < endpointMeshWidth a b :=
  sub_pos.mpr (normShift_strictMonoOn_nonneg ha (ha.trans hab.le) hab)

theorem endpointBin_cover {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (n : ℕ) :
    (⋃ i : Fin (4^n), endpointBin a b n i) = Ioc (normShift a) (normShift b) := by
  have h := meshBin_children (a:=normShift a) (endpoint_mesh_pos ha hab) 0 n 0
  simpa only [zero_add,zero_mul,meshBin,meshWidth,pow_zero,div_one,Nat.cast_zero,one_mul,
    zero_mul,zero_add,add_zero,add_sub_cancel,endpointMeshStart] using h

theorem endpointBin_subset {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {n : ℕ} (i : Fin (4^n)) :
    endpointBin a b n i ⊆ Ioc (normShift a) (normShift b) := by
  rw [← endpointBin_cover ha hab n]
  exact subset_iUnion (fun i : Fin (4^n) => endpointBin a b n i) i

private theorem normShift_image_Ioc_eq {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    normShift '' Ioc a b = Ioc (normShift a) (normShift b) := by
  ext U
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨normShift_strictMonoOn_nonneg ha (ha.trans ht.1.le) ht.1,
      endpointNormShift_mono (ha.trans ht.1.le) (ha.trans hab.le) ht.2⟩
  · intro hU
    have ha' : 0 ≤ normShift a := by unfold normShift; positivity
    have hb' : normShift b ≤ 3/2 := by
      have h₀ := ha.trans hab.le
      unfold normShift
      apply (div_le_iff₀ (by positivity : 0 < 1+b)).2
      linarith only [hb]
    have hU₀ := ha'.trans hU.1.le
    have hU₃ : 0 < 3-U := by linarith only [hb',hU.2]
    let t := U/(3-U)
    have hleft : a < t := by
      apply (lt_div_iff₀ hU₃).2
      have h₁ := (div_lt_iff₀ (by positivity : 0 < 1+a)).mp (show 3*a/(1+a) < U from hU.1)
      nlinarith only [h₁]
    have hright : t ≤ b := by
      apply (div_le_iff₀ hU₃).2
      have h₁ := (le_div_iff₀ (by have := ha.trans hab.le; positivity : 0 < 1+b)).mp
        (show U ≤ 3*b/(1+b) from hU.2)
      nlinarith only [h₁]
    refine ⟨t,⟨hleft,hright⟩,?_⟩
    have ht₁ : 0 < 1+t := by have := ha.trans hleft.le; positivity
    unfold normShift
    apply (div_eq_iff ht₁.ne').2
    dsimp [t]
    field_simp [hU₃.ne']
    ring

theorem endpointBin_diam {a c : ℝ} (hc : 0 < c) (hc' : c ≤ 3/128) (n i : ℕ) :
    EndpointBinBound n (meshBin a c n i) := by
  intro x hx y hy
  refine (meshBin_diameter hc n i x hx y hy).trans ?_
  unfold meshWidth
  rw [← div_div]
  exact div_le_div_of_nonneg_right hc' (by positivity)

theorem endpointMesh_diam {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hc : endpointMeshWidth a b ≤ 3/128)
    (n i : ℕ) : EndpointBinBound n (endpointBin a b n i) :=
  endpointBin_diam (endpoint_mesh_pos ha hab) hc n i

private theorem endpointT_compare {a b K L A J : ℝ} {z : Zone}
    (ha : 1/2 < a) (hb : b ≤ 1)
    (hstrip : Icc (normShift a) (normShift b) ⊆ strip)
    (hA : EndpointActiveEstimates a b z L K A J)
    {S : Set ℝ} (hS : S ⊆ Icc (normShift a) (normShift b)) {m : ℕ} (hd : EndpointBinBound m S)
    {t u : ℝ} (ht : t ∈ Icc a b) (hu : u ∈ Icc a b) (hbt : normShift t ∈ S) (hbu : normShift u ∈ S) :
    exteriorT m t ≤ (max 1 K)^2*exteriorT m u := by
  let W := max (1:ℝ) K
  have hW : 1 ≤ W := le_max_left _ _
  have hbound (k : ℕ) (hk : k ≤ m) {v v' : ℝ} (hv : v ∈ Icc a b) (hv' : v' ∈ Icc a b)
      (hSv : normShift v ∈ S) (hSv' : normShift v' ∈ S) : energyIncrement k v ≤ W*energyIncrement k v' := by
    let P := List.replicate k (192:ℤ)
    have hp : shortPrefix 192 P := originalPrefix_short _ ⟨k,rfl⟩
    have hh := hA.active P hp hS (hd.monoDepth (by simpa [P] using hk)) _ hSv'
    have hD := four_historyDU_append_le_active P [] (hS.trans hstrip) hSv (C:=1) zero_le_one
      (fun x => max_le (by linarith only [abs_nonneg x]) zero_le_one)
    simp only [List.append_nil,one_mul] at hD
    have h := hD.trans (hh.trans (mul_le_mul_of_nonneg_right (le_max_right 1 K) (by exact mul_nonneg (by norm_num) (historyDU_nonneg _ _))))
    rw [historyDU_normShift,historyDU_normShift,historyD_original k (ha.le.trans hv.1) (hv.2.trans hb),
      historyD_original k (ha.le.trans hv'.1) (hv'.2.trans hb)] at h
    linarith only [h]
  have henergy (k : ℕ) (hk : k ≤ m) := hbound k hk ht hu hbt hbu
  have hhistory (k : ℕ) (hk : k ≤ m) : exteriorHistory k t ≤ W*exteriorHistory k u := by
    induction k with
    | zero =>
      unfold exteriorHistory
      exact max_le (hW.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) (energyIncrement 0 u)) (zero_le_one.trans hW)))
        ((henergy 0 hk).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans hW)))
    | succ k ih =>
      unfold exteriorHistory
      exact max_le ((ih (Nat.le_of_succ_le hk)).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (zero_le_one.trans hW)))
        ((henergy (k+1) hk).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans hW)))
  have htD := energyIncrement_pos m (ha.trans_le ht.1) (ht.2.trans hb)
  have huD := energyIncrement_pos m (ha.trans_le hu.1) (hu.2.trans hb)
  have hflip := hbound m le_rfl hu ht hbu hbt
  change exteriorHistory m t / energyIncrement m t ≤ W^2*(exteriorHistory m u/energyIncrement m u)
  rw [← mul_div_assoc,div_le_div_iff₀ htD huD]
  exact (mul_le_mul (hhistory m le_rfl) hflip huD.le (by
    exact mul_nonneg (zero_le_one.trans hW) (zero_le_one.trans (exteriorHistory_one_le _ _)))).trans_eq (by ring)

def endpointEarlyEvent (a b ρ : ℝ) (n : ℕ) (w : ℝ) (s : ℕ) : Set ℝ :=
  {t ∈ Ioc a b | s=0 ∨ threshold ρ w s < exteriorT (prefixIndex n w) t}

noncomputable def endpointSelected (a b ρ : ℝ) (n : ℕ) (w : ℝ) (s : ℕ) :
    Finset (Fin (4^(prefixIndex n w))) := by
  classical
  exact univ.filter fun i => (normShift '' endpointEarlyEvent a b ρ n w s ∩ endpointBin a b (prefixIndex n w) i).Nonempty

abbrev endpointCover (a b ρ : ℝ) (n : ℕ) (w : ℝ) (s : ℕ) : Set ℝ :=
  ⋃ i : (endpointSelected a b ρ n w s), endpointBin a b (prefixIndex n w) i.val

theorem endpointCover_subset {a b ρ : ℝ} (ha : 0 ≤ a) (hab : a < b) (n : ℕ) (w : ℝ) (s : ℕ) :
    endpointCover a b ρ n w s ⊆ Ioc (normShift a) (normShift b) :=
  iUnion_subset fun i => endpointBin_subset ha hab i.val

theorem endpointCover_covers {a b ρ : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (n : ℕ) (w : ℝ) (s : ℕ) :
    normShift '' endpointEarlyEvent a b ρ n w s ⊆ endpointCover a b ρ n w s := by
  classical
  intro U hU
  have hU' : U ∈ Ioc (normShift a) (normShift b) := by
    rw [← normShift_image_Ioc_eq ha hab hb]
    exact Set.image_mono (show endpointEarlyEvent a b ρ n w s ⊆ Ioc a b from fun _ ht => ht.1) hU
  rw [← endpointBin_cover ha hab (prefixIndex n w)] at hU'
  obtain ⟨i,hi⟩ := mem_iUnion.mp hU'
  have hi' : i ∈ endpointSelected a b ρ n w s := mem_filter.mpr ⟨mem_univ _,⟨U,hU,hi⟩⟩
  exact mem_iUnion.mpr ⟨⟨i,hi'⟩,hi⟩

/-- The saturated early history has the same exponential measure as the layer event. -/
theorem endpointCover_measure {a b ρ K L A J F : ℝ} {z : Zone} {d : ℕ}
    (ha : 1/2 < a) (hab : a < b) (hb : b ≤ 1) (hρ : 1 ≤ ρ)
    (hB : endpointMeshWidth a b ≤ 3/128) (hstrip : Icc (normShift a) (normShift b) ⊆ strip)
    (hA : EndpointActiveEstimates a b z L K A J) (hF : 0 ≤ F)
    (hfifth : ∀ j : ℕ, (∫ t in Ioc a b, exteriorT j t^5) ≤ F*((j:ℝ)+1)^d*ρ^j) :
    ∃ C ≥ 0, ∀ n : ℕ, ∀ w > (0:ℝ), ∀ s : ℕ,
      volume.real (endpointCover a b ρ n w s) ≤ C*((n:ℝ)+1)^d*Real.exp (-((s:ℝ)/1000000)*w) := by
  let W := (max (1:ℝ) K)^2
  have hW : 0 < W := pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _
  have ha₀ : 0 ≤ a := (by norm_num : (0:ℝ) ≤ 1/2).trans ha.le
  refine ⟨2*(F*ρ*W^5+(b-a)),by positivity,?_⟩
  intro n w hw s
  let j := prefixIndex n w
  let S := endpointCover a b ρ n w s
  let T := {t ∈ Ioc a b | normShift t ∈ S}
  have hS := endpointCover_subset (ρ:=ρ) ha₀ hab n w s
  have hT : T ⊆ Icc (1/2:ℝ) 1 := fun t ht => ⟨(ha.trans ht.1.1).le,ht.1.2.trans hb⟩
  have hEq : normShift '' T = S := by
    apply subset_antisymm
    · rintro _ ⟨t,ht,rfl⟩
      exact ht.2
    · intro U hU
      have h := hS hU
      rw [← normShift_image_Ioc_eq ha₀ hab hb] at h
      obtain ⟨t,ht,rfl⟩ := h
      exact ⟨t,⟨ht,hU⟩,rfl⟩
  have hvol := normShift_image_volume_le hT
  rw [hEq] at hvol
  have hvolT : volume.real T = (endpointMeasure a b).real T := by
    rw [measureReal_restrict_apply' measurableSet_Ioc,inter_eq_left.mpr (show T ⊆ Ioc a b from fun _ h => h.1)]
  rw [hvolT] at hvol
  rcases eq_or_ne s 0 with rfl | hs
  · have hV : (endpointMeasure a b).real T ≤ b-a := by
      refine (measureReal_mono (show T ⊆ Ioc a b from fun _ h => h.1)).trans_eq ?_
      rw [measureReal_restrict_apply_self,Real.volume_real_Ioc_of_le hab.le]
    simp only [Nat.cast_zero,zero_div,neg_zero,zero_mul,Real.exp_zero,mul_one]
    apply hvol.trans ((mul_le_mul_of_nonneg_left hV (by norm_num)).trans ?_)
    have hpow : 1 ≤ ((n:ℝ)+1)^d := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
    have hC : 0 ≤ 2*(F*ρ*W^5+(b-a)) := by positivity
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by norm_num)).trans (le_mul_of_one_le_right hC hpow)
  · have hhigh (t : ℝ) (ht : t ∈ T) : ∃ u, threshold ρ w s < exteriorT j u ∧ exteriorT j u ≤ W*exteriorT j t := by
      classical
      obtain ⟨i,hi⟩ := mem_iUnion.mp ht.2
      have hmem : i.val ∈ endpointSelected a b ρ n w s := i.property
      obtain ⟨U,⟨u,hu,rfl⟩,hU⟩ := (mem_filter.mp hmem).2
      refine ⟨u,hu.2.resolve_left hs,?_⟩
      exact endpointT_compare ha hb hstrip hA
        ((endpointBin_subset ha₀ hab i.val).trans Ioc_subset_Icc_self)
        (endpointMesh_diam ha₀ hab hB j i.val.val) (Ioc_subset_Icc_self hu.1) (Ioc_subset_Icc_self ht.1) hU hi
    have hjle : j ≤ n := min_le_left _ _
    have hj : (j:ℝ) ≤ (1033/1000:ℝ)*w+1 :=
      (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.ceil_lt_add_one (by positivity)).le
    have hf : (∫ t in Ioc a b, exteriorT j t ^ 5) ≤ (F*((n:ℝ)+1)^d)*ρ^j := by
      apply (hfifth j).trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hF
      have hjn : (j:ℝ) ≤ n := Nat.cast_le.mpr hjle
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hjn]) _
    have hTsize := balanced_layer_cover_markov ha hab.le hb (show 0 ≤ F*((n:ℝ)+1)^d by positivity)
      hρ hw hW hj hf (by simpa only [threshold] using hhigh)
    apply hvol.trans ((mul_le_mul_of_nonneg_left hTsize (by norm_num)).trans ?_)
    nlinarith only [mul_nonneg (show 0 ≤ b-a from sub_nonneg.mpr hab.le)
      (show 0 ≤ ((n:ℝ)+1)^d*Real.exp (-((s:ℝ)/1000000)*w) by positivity)]

end Favard.BalancedSchedule
