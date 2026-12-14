import Favard.ExteriorUI
import Favard.Cover

noncomputable section
open MeasureTheory Set Filter Finset
namespace Favard

/-- Positive variation on a compact interval gives the precise finite-rate majorant. -/
theorem exteriorRateBound_of_summable {a b : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (h : Summable fun k : ℕ => ∫ t in a..b, recipCost t k) : exteriorRateBound a b := by
  obtain ⟨hp,hi,_⟩ := recipCost_tonelli ha hab hb h
  refine ⟨2,by norm_num,fun t => 1/tilt t + ∑' k,recipCost t k,
    (intervalIntegrable_recipTilt ha hab).1.add hi.1,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc,hp] with t ht hsum
  have ht₀ := ha.trans ht.1
  have hT : 0 < tilt t := by unfold tilt; exact div_pos (by linarith) (by linarith)
  have hnn : 0 ≤ ∑' k, recipCost t k := tsum_nonneg (recipCost_nonneg t)
  refine ⟨add_nonneg (by positivity) hnn,?_⟩
  intro j k hj
  have hh := energy_ratio_bound hj ht₀ (ht.2.trans hb)
  have hs := hsum.sum_le_tsum (range k) (fun i _ => recipCost_nonneg t i)
  linarith only [hh,hs,hnn,one_div_pos.mpr hT]

/-- Majorant on the portion of one certificate row actually used. -/
def patchRateBound (S : Set ℝ) : Prop := ∃ C : ℝ, 0<C ∧ ∃ W : ℝ → ℝ,
  IntegrableOn W S ∧ ∀ᵐ t ∂volume.restrict S, 0 ≤ W t ∧ ∀ j k : ℕ, j ≤ k →
      energy j t / energyIncrement k t ≤ C*(1+j+W t)

theorem patchRateBound_mono {S T : Set ℝ} (hs : S ⊆ T) (h : patchRateBound T) : patchRateBound S := by
  obtain ⟨C,hC,W,hi,h⟩ := h
  exact ⟨C,hC,W,hi.mono_set hs,h.filter_mono (ae_mono (Measure.restrict_mono_set volume hs))⟩

theorem patchRateBound_of_finite_cover {ι : Type*} [Fintype ι] {S : Set ℝ} (hmS : MeasurableSet S)
    (R : ι → Set ℝ) (hm : ∀ i, MeasurableSet (R i))
    (hc : ∀ t ∈ S, ∃ i, t ∈ R i) (h : ∀ i, patchRateBound (R i)) : patchRateBound S := by
  classical
  choose C hC W hi h using h
  let g := fun i => (R i).indicator (fun t => |W i t|)
  let B := 1+∑ i, C i
  have hB : 0<B := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => (hC i).le)
  have hg (i : ι) : Integrable (g i) volume :=
    (integrable_indicator_iff (hm i)).mpr (hi i).abs
  have hgn (i : ι) (t : ℝ) : 0 ≤ g i t := indicator_nonneg (fun _ _ => abs_nonneg _) _
  refine ⟨B,hB,fun t => ∑ i,g i t, (integrable_finsetSum _ (fun i _ => hg i)).integrableOn,?_⟩
  apply (ae_restrict_iff' hmS).mpr
  filter_upwards [ae_all_iff.mpr (fun i => (ae_restrict_iff' (hm i)).mp (h i))] with t ht
  intro hs
  obtain ⟨i,hr⟩ := hc t hs
  have hn := (ht i hr).1
  have hW : W i t ≤ ∑ j,g j t := by
    calc
      _ = g i t := by simp [g,hr,abs_of_nonneg hn]
      _ ≤ _ := single_le_sum (fun j _ => hgn j t) (mem_univ i)
  have hC' : C i ≤ B := (single_le_sum (fun j _ => (hC j).le) (mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)
  refine ⟨sum_nonneg (fun j _ => hgn j t),?_⟩
  intro j k hj
  exact ((ht i hr).2 j k hj).trans (mul_le_mul hC' (by linarith only [hW])
    (by positivity [hn]) hB.le)

private instance : Fintype Cover.Band where
  elems := {.first,.gapOne,.middle,.gapTwo,.third,.gapThree,.flatOuter,.flatInner}
  complete := by intro b; cases b <;> decide

def rowSlopeSet (c : ℝ) (b : Cover.Band) (r : Cover.Row) : Set ℝ :=
  Ioc c 1 ∩ (fun t : ℝ => 3*t/(1+t)) ⁻¹'
    (Icc b.assigned.1.val b.assigned.2.val ∩ Icc r.ends.1.val r.ends.2.val)

theorem measurableSet_rowSlopeSet (c : ℝ) (b : Cover.Band) (r : Cover.Row) :
    MeasurableSet (rowSlopeSet c b r) := by
  apply measurableSet_Ioc.inter
  exact (measurableSet_Icc.inter measurableSet_Icc).preimage
    ((measurable_const.mul measurable_id).div (measurable_const.add measurable_id))

theorem exteriorRateBound_of_rows {c : ℝ} (hc : 1/2 < c)
    (h : ∀ b : Cover.Band, ∀ r ∈ b.rows, patchRateBound (rowSlopeSet c b r)) :
    exteriorRateBound c 1 := by
  let ι := Σ b : Cover.Band, Fin b.rows.length
  let R := fun i : ι => rowSlopeSet c i.1 (i.1.rows.get i.2)
  apply patchRateBound_of_finite_cover measurableSet_Ioc R (fun _ => measurableSet_rowSlopeSet ..)
  · intro t ht
    have hband := (Cover.witnessed_iff _).mp (Cover.cover_t (hc.trans ht.1).le ht.2)
    obtain ⟨b,hl,hu,r,hr,hr'⟩ := Cover.assigned_u hband.1 hband.2
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hr
    refine ⟨⟨b,j⟩,ht,⟨hl,hu⟩,?_⟩
    simpa only [hj,Cover.Row.On,Set.mem_Icc] using hr'
  · intro i
    exact h i.1 _ (List.get_mem ..)

end Favard
