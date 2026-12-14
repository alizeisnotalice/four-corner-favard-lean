import Favard.BalancedHistoryRecurrences
import Favard.BalancedHistoryMargin

/-! One nonzero long stage, after the moved-prefix short bounds are available. -/
noncomputable section
namespace Favard.BalancedSchedule

theorem historyR_long_stage {i h k : ℤ} {alpha d C A cap previous S Y beta B : ℝ}
    (ha : 0 < alpha) (hk : (i:ℝ)+alpha*h=(1+alpha)*k)
    (hd : 0 < d) (hC : 0 ≤ C) (hA : 0 < A) (hS : 0 ≤ S)
    (hB : (1/2+S)/d ≤ B) (hB' : 2*((1/2+S)/d)-beta ≤ B)
    (hc : 0 ≤ tiltPsi i+alpha*tiltPsi h-(1+alpha)*tiltPsi k)
    (hstrict : recurrenceCost alpha previous cap
      (tiltPsi i+alpha*tiltPsi h-(1+alpha)*tiltPsi k) B < Y) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ w ≥ W, ∀ {P : List ℤ} {b : ℕ} {t : ℝ},
      1/2 < t → t ≤ 1 → beta*w ≤ P.length →
      (∀ l ≤ b, Real.exp (-previous*w) ≤ historyR P k l t) →
      (∀ l ≤ b, historyR P h l t ≤ A*Real.exp (cap*w)) →
      (∀ l < b,
        let q := min l ((P.length+l)/2)
        let Q := P++List.replicate (l-q) i
        Real.exp (-S*w) ≤ historyR Q i q t ∧
          |historyR Q i (q+1) t-historyR Q i q t| ≤ C*Real.exp (w/2-d*q)) →
      Real.exp (-Y*w) ≤ historyR P i b t := by
  let c := tiltPsi i+alpha*tiltPsi h-(1+alpha)*tiltPsi k
  let s := recurrenceCost alpha previous cap c B
  let eps := (Y-s)/(2*(c+1))
  let s' := recurrenceCost alpha previous cap c (B+eps)
  let factor := Real.exp (-c)/(A^alpha)
  change 0 ≤ c at hc
  have hslack : 0 < Y-s := sub_pos.mpr hstrict
  have hc' : 0 < c+1 := by linarith
  have heps : 0 < eps := div_pos hslack (by positivity)
  have hf : 0 < factor := div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hA _)
  have hceps : c*eps ≤ (Y-s)/2 := by
    calc
      _ ≤ (c+1)*eps := by gcongr; linarith
      _ = _ := by dsimp only [eps]; field_simp [hc'.ne']
  have hs' : s' < Y := by
    have h := show s'=s+c*eps by dsimp [s',s,recurrenceCost]; ring
    linarith only [h,hceps,hslack]
  obtain ⟨U,hU,hGeom⟩ := balancedLongCut_uniform hd heps hC
  obtain ⟨V,hV,hMargin⟩ := balanced_exponent_margin_eventual
    (A:=3/4*factor) (B:=1) (by positivity) (sub_pos.mpr hs')
  refine ⟨max U V,hU.trans (le_max_left _ _),?_⟩
  intro w hw P b t ht hu hm hprev hopp hshort
  have hw₀ : 0 ≤ w := by linarith [hU,(le_max_left U V).trans hw]
  let K := ⌈(B+eps)*w⌉₊
  have hK : (B+eps)*w ≤ K := Nat.le_ceil _
  have hCut : 0 ≤ (B+eps)*w :=
    mul_nonneg (add_nonneg ((div_nonneg (by linarith) hd.le).trans hB) heps.le) hw₀
  have hK' : (K:ℝ) ≤ (B+eps)*w+1 := (Nat.ceil_lt_add_one hCut).le
  have hStart (l : ℕ) (hl : l ≤ min K b) :
      factor*Real.exp (-s'*w) ≤ historyR P i l t := by
    obtain ⟨hlK,hlb⟩ := le_min_iff.mp hl
    exact historyR_lower_before_cut ha hk ht hu hA
      ((Nat.cast_le.mpr hlK).trans hK') (hprev l hlb) (hopp l hlb) hc
  have hGain : Real.exp (-Y*w) ≤ (3/4)*factor*Real.exp (-s'*w) := by
    have h := mul_le_mul_of_nonneg_right (hMargin w ((le_max_right U V).trans hw))
      (Real.exp_pos (-Y*w)).le
    rw [one_mul,mul_assoc,← Real.exp_add,show (Y-s')*w+-Y*w = -s'*w by ring] at h
    exact h
  by_cases hb : K ≤ b
  · apply hGain.trans
    have hGeom' := hGeom w ((le_max_left U V).trans hw)
    have hInc (l : ℕ) (_ : K ≤ l) (hl : l < b) :
        |historyR P i (l+1) t/historyR P i l t-1| ≤
        C*Real.exp (d*((1/2+S)/d)*w-d*(min l ((P.length+l)/2):ℕ)) := by
      let q := min l ((P.length+l)/2)
      obtain ⟨hlo,hinc⟩ := hshort l hl
      have hq : q ≤ l := min_le_left _ _
      have hr := historyR_reblocked_increment P i (l-q) q ht hu hC hlo hinc
      rw [Nat.sub_add_cancel hq] at hr
      have hcost : d*((1/2+S)/d) = 1/2+S := by field_simp
      simpa only [q,hcost] using hr
    have h := balancedLongCut_exp (b:=(1/2+S)/d) (m:=P.length) (F:=fun l => historyR P i l t)
      hw₀ heps.le hd hC (historyR_pos P i · ht hu) hb hK hm hB hB' hGeom' hInc
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hStart K (le_min le_rfl hb)) (by norm_num)).trans h
  · apply hGain.trans
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) (by norm_num)).trans
      (hStart b (le_min (le_of_not_ge hb) le_rfl))

end Favard.BalancedSchedule
