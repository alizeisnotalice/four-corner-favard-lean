import Favard.LaggedRunLaw
import Favard.BalancedHistoryRecurrences
import Favard.BalancedHistoryBaseStage

/-! Short and unrestricted growth stages for the actual delayed rates.
The scalar cutoff estimates are reused from the balanced history argument. -/
noncomputable section
open Favard.BalancedSchedule
namespace Favard

/-- The one-step lower estimate up to a linear cutoff with one ceiling digit.
The factor for that digit is displayed explicitly. -/
theorem laggedRunR_lower_before_cut {i h k : ℝ} {alpha previous cap cut C w : ℝ}
    (ha : 0 < alpha) (hk : (i:ℝ)+alpha*h=(1+alpha)*k) {P : List ℝ} {n : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc laggedFirstGapLeft laggedFirstGapRight) (hC : 0 < C)
    (hcut : (n:ℝ) ≤ cut*w+1)
    (hprev : Real.exp (-previous*w) ≤ laggedRunR P k n t)
    (hopp : laggedRunR P h n t ≤ C*Real.exp (cap*w))
    (hc : 0 ≤ laggedPsi i+alpha*laggedPsi h-(1+alpha)*laggedPsi k) :
    let c := laggedPsi i+alpha*laggedPsi h-(1+alpha)*laggedPsi k
    (Real.exp (-c)/(C^alpha))*Real.exp (-recurrenceCost alpha previous cap c cut*w) ≤ laggedRunR P i n t := by
  let c := laggedPsi i+alpha*laggedPsi h-(1+alpha)*laggedPsi k
  have hprev' : Real.exp ((-previous*w)*(1+alpha)) ≤ (laggedRunR P k n t)^(1+alpha) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow (Real.exp_pos _).le hprev (by linarith)
  have hO : 0 < laggedRunR P h n t := laggedRunR_pos P h n ht
  have hopp' : (laggedRunR P h n t)^alpha ≤ C^alpha*Real.exp ((cap*w)*alpha) := by
    rw [Real.exp_mul,← Real.mul_rpow hC.le (Real.exp_pos _).le]
    exact Real.rpow_le_rpow hO.le hopp ha.le
  have hd : Real.exp (-c*(cut*w+1)) ≤ Real.exp (-c*n) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hcut (neg_nonpos.mpr hc))
  change (Real.exp (-c)/(C^alpha))*Real.exp (-recurrenceCost alpha previous cap c cut*w) ≤ _
  calc
    _ = (C^alpha)⁻¹*Real.exp (-c+(-recurrenceCost alpha previous cap c cut*w)) := by
      rw [Real.exp_add]
      ring
    _ = (C^alpha)⁻¹*Real.exp
        ((-c*(cut*w+1)+(-previous*w)*(1+alpha))+-((cap*w)*alpha)) := by
      congr 2
      unfold recurrenceCost
      ring
    _ = (Real.exp (-c*(cut*w+1))*Real.exp ((-previous*w)*(1+alpha))) /
        (C^alpha*Real.exp ((cap*w)*alpha)) := by
      rw [Real.exp_add,Real.exp_add,Real.exp_neg]
      ring
    _ ≤ (Real.exp (-c*n)*(laggedRunR P k n t)^(1+alpha))/(laggedRunR P h n t)^alpha :=
      div_le_div₀ (mul_nonneg (Real.exp_pos _).le
        (Real.rpow_nonneg (laggedRunR_pos P k n ht).le _))
        (mul_le_mul hd hprev' (Real.exp_pos _).le (Real.exp_pos _).le)
        (Real.rpow_pos_of_pos hO _) hopp'
    _ ≤ _ := laggedRunR_lower_compare ha hk P n ht

/-- Reblocking the increment divides by the rate of a short remaining run.
A lower bound for that denominator costs exactly its short exponent. -/
theorem laggedRunR_reblocked_increment (P : List ℝ) (h : ℝ) (k l : ℕ) {t S w d C : ℝ}
    (ht : t ∈ Set.Icc laggedFirstGapLeft laggedFirstGapRight) (hC : 0 ≤ C)
    (hshort : Real.exp (-S*w) ≤ laggedRunR (P++List.replicate k h) h l t)
    (hinc : |laggedRunR (P++List.replicate k h) h (l+1) t-
      laggedRunR (P++List.replicate k h) h l t| ≤ C*Real.exp (w/2-d*l)) :
    |laggedRunR P h (k+l+1) t/laggedRunR P h (k+l) t-1| ≤
      C*Real.exp ((1/2+S)*w-d*l) := by
  rw [laggedRunR_reblock P h k l ht]
  let r := laggedRunR (P++List.replicate k h) h l t
  have hr : 0 < r := laggedRunR_pos _ _ _ ht
  conv_lhs => rw [← div_self hr.ne',← sub_div,abs_div,abs_of_pos hr]
  calc
    _ ≤ (C*Real.exp (w/2-d*l))/Real.exp (-S*w) :=
      div_le_div₀ (by positivity) hinc (Real.exp_pos _) hshort
    _ = _ := by
      rw [mul_div_assoc C,← Real.exp_sub]
      congr 2
      ring

theorem laggedRunR_short_stage {i h k : ℝ} {alpha d C A cap previous S : ℝ}
    (ha : 0 < alpha) (hk : (i:ℝ)+alpha*h=(1+alpha)*k)
    (hd : 0 < d) (hC : 0 ≤ C) (hA : 0 < A) (hS : 0 ≤ S)
    (hc : 0 ≤ laggedPsi i+alpha*laggedPsi h-(1+alpha)*laggedPsi k)
    (hstrict : recurrenceCost alpha previous cap
      (laggedPsi i+alpha*laggedPsi h-(1+alpha)*laggedPsi k) ((1/2+S)/d) < S) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ w ≥ W, ∀ {P : List ℝ} {b : ℕ} {t : ℝ},
      t ∈ Set.Icc laggedFirstGapLeft laggedFirstGapRight →
      (∀ l ≤ b, Real.exp (-previous*w) ≤ laggedRunR P k l t) →
      (∀ l ≤ b, laggedRunR P h l t ≤ A*Real.exp (cap*w)) →
      (∀ l < b, |laggedRunR P i (l+1) t-laggedRunR P i l t| ≤ C*Real.exp (w/2-d*l)) →
      Real.exp (-S*w) ≤ laggedRunR P i b t := by
  let cost := laggedPsi i+alpha*laggedPsi h-(1+alpha)*laggedPsi k
  let cut := (1/2+S)/d
  let factor := Real.exp (-cost)/(A^alpha)
  have hcut : 0 ≤ cut := div_nonneg (by linarith) hd.le
  have hf : 0 < factor := div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hA _)
  obtain ⟨W,hW,hstage⟩ := balancedShortCut_uniform hd hC hf hstrict
  refine ⟨W,hW,?_⟩
  intro w hw P b t ht hprev hopp hinc
  let K := ⌈cut*w⌉₊
  have hw₀ : 0 ≤ w := by linarith
  have hK : (1/2+S)*w ≤ d*(K:ℝ) := by
    calc
      _ = cut*w*d := by dsimp [cut]; field_simp
      _ ≤ (K:ℝ)*d := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hd.le
      _ = _ := by ring
  have hK' : (K:ℝ) ≤ cut*w+1 := (Nat.ceil_lt_add_one (mul_nonneg hcut hw₀)).le
  exact hstage w hw (fun l => laggedRunR P i l t) K b hK
    (fun l hl => by
      obtain ⟨hlK,hlb⟩ := le_min_iff.mp hl
      exact laggedRunR_lower_before_cut ha hk ht hA
        ((Nat.cast_le.mpr hlK).trans hK') (hprev l hlb) (hopp l hlb) hc)
    (fun l _ hl => hinc l hl)

theorem laggedRunR_long_stage {i h k : ℝ} {alpha d C A cap previous S Y beta B : ℝ}
    (ha : 0 < alpha) (hk : (i:ℝ)+alpha*h=(1+alpha)*k)
    (hd : 0 < d) (hC : 0 ≤ C) (hA : 0 < A) (hS : 0 ≤ S)
    (hB : (1/2+S)/d ≤ B) (hB' : 2*((1/2+S)/d)-beta ≤ B)
    (hc : 0 ≤ laggedPsi i+alpha*laggedPsi h-(1+alpha)*laggedPsi k)
    (hstrict : recurrenceCost alpha previous cap
      (laggedPsi i+alpha*laggedPsi h-(1+alpha)*laggedPsi k) B < Y) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ w ≥ W, ∀ {P : List ℝ} {b : ℕ} {t : ℝ},
      t ∈ Set.Icc laggedFirstGapLeft laggedFirstGapRight → beta*w ≤ P.length →
      (∀ l ≤ b, Real.exp (-previous*w) ≤ laggedRunR P k l t) →
      (∀ l ≤ b, laggedRunR P h l t ≤ A*Real.exp (cap*w)) →
      (∀ l < b,
        let q := min l ((P.length+l)/2)
        let Q := P++List.replicate (l-q) i
        Real.exp (-S*w) ≤ laggedRunR Q i q t ∧
          |laggedRunR Q i (q+1) t-laggedRunR Q i q t| ≤ C*Real.exp (w/2-d*q)) →
      Real.exp (-Y*w) ≤ laggedRunR P i b t := by
  let c := laggedPsi i+alpha*laggedPsi h-(1+alpha)*laggedPsi k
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
  intro w hw P b t ht hm hprev hopp hshort
  have hw₀ : 0 ≤ w := by linarith [hU,(le_max_left U V).trans hw]
  let K := ⌈(B+eps)*w⌉₊
  have hK : (B+eps)*w ≤ K := Nat.le_ceil _
  have hCut : 0 ≤ (B+eps)*w :=
    mul_nonneg (add_nonneg ((div_nonneg (by linarith) hd.le).trans hB) heps.le) hw₀
  have hK' : (K:ℝ) ≤ (B+eps)*w+1 := (Nat.ceil_lt_add_one hCut).le
  have hStart (l : ℕ) (hl : l ≤ min K b) :
      factor*Real.exp (-s'*w) ≤ laggedRunR P i l t := by
    obtain ⟨hlK,hlb⟩ := le_min_iff.mp hl
    exact laggedRunR_lower_before_cut ha hk ht hA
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
        |laggedRunR P i (l+1) t/laggedRunR P i l t-1| ≤
        C*Real.exp (d*((1/2+S)/d)*w-d*(min l ((P.length+l)/2):ℕ)) := by
      let q := min l ((P.length+l)/2)
      obtain ⟨hlo,hinc⟩ := hshort l hl
      have hq : q ≤ l := min_le_left _ _
      have hr := laggedRunR_reblocked_increment P i (l-q) q ht hC hlo hinc
      rw [Nat.sub_add_cancel hq] at hr
      have hcost : d*((1/2+S)/d) = 1/2+S := by field_simp
      simpa only [q,hcost] using hr
    have h := balancedLongCut_exp (b:=(1/2+S)/d) (m:=P.length) (F:=fun l => laggedRunR P i l t)
      hw₀ heps.le hd hC (laggedRunR_pos P i · ht) hb hK hm hB hB' hGeom' hInc
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hStart K (le_min le_rfl hb)) (by norm_num)).trans h
  · apply hGain.trans
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) (by norm_num)).trans
      (hStart b (le_min (le_of_not_ge hb) le_rfl))

end Favard
