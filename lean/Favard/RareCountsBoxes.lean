import Favard.RareCountsBase

/-! Fixed angular-shell envelopes for all active prefix labels in the endpoint region. -/
noncomputable section
open Set MeasureTheory Filter
namespace Favard

def rareWidth (n : ℕ) : ℝ := ((4:ℝ)^n)⁻¹
def rarePulseWidth (mark : Bool) (b : ℝ) : ℝ := if mark then 2*b else 1
def rareOffset (mark : Bool) (b : ℝ) (c : ℕ) : ℝ := if mark then ((c:ℝ)+1)/4-b else 0
def rareAnchor (mark : Bool) (k : ℕ) (b : ℝ) (ic : ℕ × ℕ) : ℝ :=
  ((ic.1:ℝ) + rareOffset mark b ic.2) * rareWidth k
def rareBandWidth (mark : Bool) (k : ℕ) (b : ℝ) := rareWidth k * rarePulseWidth mark b

def rareCodes (mark : Bool) (k : ℕ) (b : ℝ) : Finset ℕ :=
  (Finset.range (4^k)).filter fun i => (i:ℝ) ≤ 10*b*(4:ℝ)^k ∧ (mark = true → rareWidth k ≤ 32*b)
def rareBoxes (mark : Bool) (k : ℕ) (b : ℝ) := rareCodes mark k b ×ˢ Finset.range 3

theorem rareWidth_pos (k : ℕ) : 0 < rareWidth k := by unfold rareWidth; positivity
theorem rareBandWidth_nonneg (mark : Bool) (k : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ rareBandWidth mark k b := mul_nonneg (rareWidth_pos _).le (by cases mark <;> simp [rarePulseWidth,hb])

private theorem rare_label {mark : Bool} {k i : ℕ} {b p y : ℝ} (hb : 0 < b) (hb' : b ≤ 1/8)
    (hp : p ∈ Icc b (2*b)) (hy : y ∈ Icc 0 (4*p)) (hi : i ∈ Finset.range (4^k))
    (hy' : (4:ℝ)^k*(y-prefixStart k i (signedSlope p)) ∈ rareSet mark p) :
    i ∈ rareCodes mark k b := by
  have hp₀ := hb.le.trans hp.1
  have hp' : p ≤ 1/4 := by linarith only [hb',hp.2]
  have ht := signedSlope_spec hp₀ hp'
  have ht₀ : 0 ≤ signedSlope p := by linarith only [ht.1]
  have hM : 0 < (4:ℝ)^k := by positivity
  let s := prefixStart k i (signedSlope p)
  have hst := prefixStart_eq_tileStart k i (Finset.mem_range.mp hi) ht₀
  have hsn : 0 ≤ s := by
    dsimp only [s]
    rw [hst]
    exact (hasTiles_prefixCoeff k).2.1 i (Finset.mem_range.mp hi) _ ht.1 ht.2.1
  have hZ := (rareSet_subset mark hp₀ hp' hy').1
  have hsle : s ≤ y := sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hM).mp hZ)
  dsimp only [s] at hsle
  rw [hst,tileStart, ht.2.2] at hsle
  push_cast at hsle
  have hcoef := (abs_le.mp ((hasTiles_prefixCoeff k).1 i (Finset.mem_range.mp hi))).1
  have hmul := mul_le_mul_of_nonneg_right hcoef hp₀
  have hcut : (i:ℝ)/(4:ℝ)^k ≤ 10*b := by linarith only [hsle,hmul,hy.2,hp.2]
  apply Finset.mem_filter.mpr
  refine ⟨hi,(div_le_iff₀ hM).mp hcut,?_⟩
  rintro rfl
  have hq : 1/4 ≤ (4:ℝ)^k*(y-s) := by
    change (_ ∈ Icc _ _ ∪ Icc _ _ ∪ Icc _ _) at hy'
    rcases hy' with (h|h)|h <;> linarith only [h.1,hp']
  have hshr := (div_le_iff₀ hM).mpr (show 1 ≤ 4*(y-s)*(4:ℝ)^k by linarith only [hq])
  change ((4:ℝ)^k)⁻¹ ≤ _
  rw [← one_div]
  linarith only [hshr,hsn,hy.2,hp.2]

private theorem residual_envelope {mark : Bool} {b p y : ℝ} (hp : p ∈ Icc b (2*b))
    (hb : 0 ≤ b) (hy : y ∈ rareSet mark p) :
    ∃ c ∈ Finset.range 3, y ∈ Icc (rareOffset mark b c) (rareOffset mark b c + rarePulseWidth mark b) := by
  cases mark with
  | false => exact ⟨0,by decide,by simpa [rareSet,rareOffset,rarePulseWidth] using hy⟩
  | true =>
    change (_ ∈ Icc _ _ ∪ Icc _ _ ∪ Icc _ _) at hy
    rcases hy with (h|h)|h
    · refine ⟨1,by decide,?_⟩
      norm_num [rareOffset,rarePulseWidth]; constructor <;> linarith only [h.1,h.2,hp.2]
    · refine ⟨0,by decide,?_⟩
      norm_num [rareOffset,rarePulseWidth]; constructor <;> linarith only [h.1,h.2,hp.2,hb]
    · refine ⟨2,by decide,?_⟩
      norm_num [rareOffset,rarePulseWidth]; constructor <;> linarith only [h.1,h.2,hp.2,hb]

def rareWordBox (mark : Bool) (k : ℕ) (b : ℝ) (ic : ℕ × ℕ) (p : ℝ) :=
  rareBox (rareAnchor mark k b ic) (prefixCoeff k ic.1) (rareBandWidth mark k b) p

theorem rareWordBox_nonneg (mark : Bool) (k : ℕ) (b : ℝ) (ic : ℕ × ℕ) (p x : ℝ) :
    0 ≤ rareWordBox mark k b ic p x := indicator_nonneg (fun _ _ => zero_le_one) _

theorem rareCount_le_boxes (mark : Bool) (k : ℕ) {b p y : ℝ} (hb : 0 < b) (hb' : b ≤ 1/8)
    (hp : p ∈ Icc b (2*b)) (hy : y ∈ Icc 0 (4*p)) :
    rareCount mark k (signedSlope p) y ≤ ∑ ic ∈ rareBoxes mark k b, rareWordBox mark k b ic p y := by
  classical
  let s := fun i => prefixStart k i (signedSlope p)
  let R i := (4:ℝ)^k*(y-s i)
  let L := rareCodes mark k b
  have ht := signedSlope_spec (hb.le.trans hp.1) (by linarith only [hb',hp.2])
  have hM : 0 < (4:ℝ)^k := by positivity
  have hM' : (4:ℝ)^k ≠ 0 := hM.ne'
  rw [rareCount_prefix, ht.2.2, rareBoxes, Finset.sum_product]
  change ∑ i ∈ Finset.range (4^k), rareBase mark p (R i) ≤ ∑ i ∈ L, _
  have hr : ∑ i ∈ Finset.range (4^k), rareBase mark p (R i) =
      ∑ i ∈ L, rareBase mark p (R i) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hn => ?_
    exact indicator_of_notMem (fun h => hn (rare_label hb hb' hp hy hi h)) _
  rw [hr]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := (Finset.mem_filter.mp hi).1
  by_cases hh : R i ∈ rareSet mark p
  · obtain ⟨c,hc,hc'⟩ := residual_envelope hp hb.le hh
    refine le_trans ?_ (Finset.single_le_sum (f:= fun c => rareWordBox mark k b (i,c) p y)
      (fun _ _ => rareWordBox_nonneg ..) hc)
    have hs := prefixStart_eq_tileStart k i (Finset.mem_range.mp hi')
      (show 0 ≤ signedSlope p by linarith only [ht.1])
    rw [tileStart,ht.2.2] at hs
    push_cast at hs
    have hh₁ := (div_le_iff₀ hM).mpr (show rareOffset mark b c ≤ (y-s i)*4^k by simpa [R,mul_comm] using hc'.1)
    have hh₂ := (le_div_iff₀ hM).mpr (show (y-s i)*4^k ≤ _ by simpa [R,mul_comm] using hc'.2)
    change s i = _ at hs
    simp only [div_eq_mul_inv] at hs hh₁ hh₂
    have hbox : y ∈ Icc (rareAnchor mark k b (i,c) + prefixCoeff k i*p)
        (rareAnchor mark k b (i,c) + prefixCoeff k i*p + rareBandWidth mark k b) := by
      simp only [rareAnchor,rareWidth,rareBandWidth,mem_Icc]
      constructor <;> linarith only [hs,hh₁,hh₂]
    simp [rareBase,hh,rareWordBox,rareBox,hbox]
  · rw [rareBase,indicator_of_notMem hh]
    exact Finset.sum_nonneg fun _ _ => rareWordBox_nonneg ..

theorem rareCodes_card (mark : Bool) (k : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (rareCodes mark k b).card * rareWidth k ≤ 10*b+rareWidth k := by
  classical
  let cut := 10*b*(4:ℝ)^k
  have hcut : 0 ≤ cut := by dsimp [cut]; positivity
  have hs : rareCodes mark k b ⊆ Finset.range (⌊cut⌋₊+1) :=
    fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff hcut).mpr (Finset.mem_filter.mp hi).2.1))
  have h1 : (rareCodes mark k b).card ≤ ⌊cut⌋₊+1 := by simpa only [Finset.card_range] using Finset.card_le_card hs
  have h2 : ((rareCodes mark k b).card : ℝ) ≤ cut+1 :=
    (show ((rareCodes mark k b).card : ℝ) ≤ (⌊cut⌋₊:ℝ)+1 by exact_mod_cast h1).trans (by linarith only [Nat.floor_le hcut])
  refine (mul_le_mul_of_nonneg_right h2 (rareWidth_pos _).le).trans_eq ?_
  dsimp [cut,rareWidth]; field_simp

theorem rareBoxes_mass (mark : Bool) (k : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (hfine : mark = false → rareWidth k ≤ 32*b) :
    ((rareBoxes mark k b).card : ℝ) * rareBandWidth mark k b ≤ 126*b*rarePulseWidth mark b := by
  by_cases he : (rareCodes mark k b).Nonempty
  · obtain ⟨i,hi⟩ := he
    have hs : rareWidth k ≤ 32*b := by
      cases mark
      · exact hfine rfl
      · exact (Finset.mem_filter.mp hi).2.2 rfl
    have h := rareCodes_card mark k hb
    have h₀ : 0 ≤ rarePulseWidth mark b := by cases mark <;> simp [rarePulseWidth,hb]
    have h1 := mul_le_mul_of_nonneg_right (show (rareCodes mark k b).card * rareWidth k ≤ 42*b by linarith only [h,hs]) h₀
    simp only [rareBoxes,Finset.card_product,Finset.card_range,Nat.cast_mul,Nat.cast_ofNat,rareBandWidth]
    linarith only [h1]
  · rw [rareBoxes,Finset.not_nonempty_iff_eq_empty.mp he]
    simp only [Finset.empty_product,Finset.card_empty,Nat.cast_zero,zero_mul]
    cases mark <;> simp [rarePulseWidth,hb] <;> positivity

end Favard
