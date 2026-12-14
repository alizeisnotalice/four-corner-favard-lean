import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The distribution function for the two base-four digits 0 and 3.
The proof uses shrinking upper and lower brackets and never enumerates words. -/
namespace Favard.BalancedRows.FlatCompact

noncomputable section

def refine (F : ℝ → ℝ) (x : ℝ) : ℝ := (F (4*x)+F (4*x-3))/2

def Seed (upper : Bool) (x : ℝ) : ℝ :=
  if upper then 1-(if 1 ≤ 1-x then 1 else 0) else if 1 ≤ x then 1 else 0

def approx (upper : Bool) : ℕ → ℝ → ℝ
  | 0 => Seed upper
  | n+1 => refine (approx upper n)

structure CDF (F : ℝ → ℝ) : Prop where
  left : ∀ x ≤ 0, F x=0
  right : ∀ x ≥ 1, F x=1
  bounds : ∀ x, 0 ≤ F x ∧ F x ≤ 1
  mono : Monotone F

theorem Seed_cdf (u : Bool) : CDF (Seed u) := by
  cases u
  · change CDF (fun x : ℝ => if 1 ≤ x then 1 else 0)
    constructor
    · intro x hx; rw [ite_eq_right (by linarith)]
    · intro x hx; rw [ite_eq_left hx]
    · intro x; split <;> norm_num
    · intro x y hxy
      dsimp only []

      by_cases hx : 1 ≤ x
      · rw [ite_eq_left hx,ite_eq_left (hx.trans hxy)]
      · rw [ite_eq_right hx]; split <;> norm_num
  · have he (x : ℝ) : Seed true x = if x ≤ 0 then 0 else 1 := by
      by_cases hx : x ≤ 0
      · simp [Seed,hx,show 1 ≤ 1-x by linarith]
      · simp [Seed,hx,show ¬1 ≤ 1-x by linarith]
    rw [show Seed true = (fun x : ℝ => if x ≤ 0 then 0 else 1) from funext he]
    constructor
    · intro x hx; rw [ite_eq_left hx]
    · intro x hx; rw [ite_eq_right (by linarith)]
    · intro x; split <;> norm_num
    · intro x y hxy
      dsimp only []

      by_cases hy : y ≤ 0
      · rw [ite_eq_left (hxy.trans hy),ite_eq_left hy]
      · rw [ite_eq_right hy]; split <;> norm_num

theorem refine_mono {F G : ℝ → ℝ} (h : F ≤ G) : refine F ≤ refine G := by
  intro x
  unfold refine
  linarith only [h (4*x),h (4*x-3)]

theorem refine_cdf {F : ℝ → ℝ} (h : CDF F) : CDF (refine F) := by
  constructor
  · intro x hx
    unfold refine
    rw [h.left _ (by linarith),h.left _ (by linarith)]
    norm_num
  · intro x hx
    unfold refine
    rw [h.right _ (by linarith),h.right _ (by linarith)]
    norm_num
  · intro x
    have ha := h.bounds (4*x)
    have hb := h.bounds (4*x-3)
    unfold refine
    exact ⟨by linarith only [ha.1,hb.1],by linarith only [ha.2,hb.2]⟩
  · intro x y hxy
    unfold refine
    linarith only [h.mono (show 4*x ≤ 4*y by linarith),h.mono (show 4*x-3 ≤ 4*y-3 by linarith)]

theorem approx_cdf (u : Bool) (n : ℕ) : CDF (approx u n) := by
  induction n with
  | zero => exact Seed_cdf u
  | succ n ih => exact refine_cdf ih

private theorem low_step (n : ℕ) : approx false n ≤ approx false (n+1) := by
  induction n with
  | zero =>
    intro x
    change Seed false x ≤ refine (Seed false) x
    by_cases hx : 1 ≤ x
    · rw [(Seed_cdf false).right x hx,(refine_cdf (Seed_cdf false)).right x hx]
    · have he : Seed false x=0 := by simp [Seed,hx]
      rw [he]
      exact ((refine_cdf (Seed_cdf false)).bounds x).1
  | succ n ih => exact refine_mono ih

private theorem high_step (n : ℕ) : approx true (n+1) ≤ approx true n := by
  induction n with
  | zero =>
    intro x
    change refine (Seed true) x ≤ Seed true x
    by_cases hx : x ≤ 0
    · rw [(Seed_cdf true).left x hx,(refine_cdf (Seed_cdf true)).left x hx]
    · have he : Seed true x=1 := by simp [Seed,show ¬1≤1-x by linarith]
      rw [he]
      exact ((refine_cdf (Seed_cdf true)).bounds x).2
  | succ n ih => exact refine_mono ih

private theorem low_le_high (n : ℕ) : approx false n ≤ approx true n := by
  induction n with
  | zero =>
    intro x
    by_cases hx : 1≤x
    · change Seed false x ≤ Seed true x
      rw [(Seed_cdf false).right x hx,(Seed_cdf true).right x hx]
    · have he : Seed false x=0 := by simp [Seed,hx]
      change Seed false x ≤ Seed true x
      rw [he]
      exact ((Seed_cdf true).bounds x).1
  | succ n ih => exact refine_mono ih

theorem approx_symm (n : ℕ) (x : ℝ) : approx true n x = 1-approx false n (1-x) := by
  induction n generalizing x with
  | zero => simp [approx,Seed]
  | succ n ih =>
    simp only [approx,refine,ih]
    rw [show 1-(4*x-3)=4*(1-x) by ring,show 1-4*x=4*(1-x)-3 by ring]
    ring

theorem approx_gap (n : ℕ) (x : ℝ) :
    approx true n x - approx false n x ≤ (1/2 : ℝ)^n := by
  induction n generalizing x with
  | zero =>
    have ha := (approx_cdf true 0).bounds x
    have hb := (approx_cdf false 0).bounds x
    simpa only [pow_zero] using (show approx true 0 x - approx false 0 x ≤ 1 by linarith only [ha.2,hb.1])
  | succ n ih =>
    simp only [approx,refine,pow_succ]
    by_cases hx : x ≤ 3/4
    · rw [(approx_cdf true n).left (4*x-3) (by linarith),(approx_cdf false n).left (4*x-3) (by linarith)]
      linarith only [ih (4*x)]
    · rw [(approx_cdf true n).right (4*x) (by linarith),(approx_cdf false n).right (4*x) (by linarith)]
      linarith only [ih (4*x-3)]

/-- Supremum of the increasing lower CDF brackets. -/
def V (x : ℝ) : ℝ := sSup (Set.range fun n => approx false n x)

theorem V_bracket (n : ℕ) (x : ℝ) : approx false n x ≤ V x ∧ V x ≤ approx true n x := by
  have hb : BddAbove (Set.range fun m => approx false m x) :=
    ⟨1,by rintro _ ⟨m,rfl⟩; exact ((approx_cdf false m).bounds x).2⟩
  refine ⟨le_csSup hb ⟨n,rfl⟩,csSup_le ⟨_,⟨0,rfl⟩⟩ ?_⟩
  rintro _ ⟨m,rfl⟩
  rcases le_total m n with h|h
  · exact ((monotone_nat_of_le_succ low_step) h x).trans (low_le_high n x)
  · exact (low_le_high m x).trans ((antitone_nat_of_succ_le high_step) h x)

theorem V_cdf : CDF V := by
  constructor
  · intro x hx
    have h := V_bracket 0 x
    rw [(approx_cdf false 0).left x hx,(approx_cdf true 0).left x hx] at h
    exact le_antisymm h.2 h.1
  · intro x hx
    have h := V_bracket 0 x
    rw [(approx_cdf false 0).right x hx,(approx_cdf true 0).right x hx] at h
    exact le_antisymm h.2 h.1
  · intro x
    have h := V_bracket 0 x
    exact ⟨((approx_cdf false 0).bounds x).1.trans h.1,h.2.trans ((approx_cdf true 0).bounds x).2⟩
  · intro x y hxy
    change sSup (Set.range fun n => approx false n x) ≤ V y
    apply csSup_le (show (Set.range fun n => approx false n x).Nonempty from ⟨_,⟨0,rfl⟩⟩)
    rintro _ ⟨n,rfl⟩
    exact ((approx_cdf false n).mono hxy).trans (V_bracket n y).1

private theorem same_of_brackets {a b : ℝ}
    (h : ∀ n : ℕ, ∃ l u : ℝ, l ≤ a ∧ a ≤ u ∧ l ≤ b ∧ b ≤ u ∧ u-l ≤ (1/2 : ℝ)^n) :
    a=b := by
  by_contra! he
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (abs_pos.mpr (sub_ne_zero.mpr he))
    (show (1/2:ℝ)<1 by norm_num)
  obtain ⟨l,u,hla,hau,hlb,hbu,hgap⟩ := h n
  have h' : |a-b| ≤ (1/2:ℝ)^n := abs_le.mpr ⟨by linarith only [hla,hbu,hgap],by linarith only [hlb,hau,hgap]⟩
  exact (not_lt_of_ge h') hn

theorem V_symm (x : ℝ) : V x = 1-V (1-x) := by
  apply same_of_brackets
  intro n
  have ha := V_bracket n x
  have hb := V_bracket n (1-x)
  rw [approx_symm n (1-x),show 1-(1-x)=x by ring] at hb
  have hh := approx_symm n x
  exact ⟨_,_,ha.1,ha.2,by linarith only [hb.2],by linarith only [hb.1,hh],approx_gap n x⟩

theorem V_fixed (x : ℝ) : V x = refine V x := by
  apply same_of_brackets
  intro n
  have ha := V_bracket (n+1) x
  have hl := refine_mono (fun y => (V_bracket n y).1) x
  have hu := refine_mono (fun y => (V_bracket n y).2) x
  have hg := approx_gap (n+1) x
  have he : (1/2:ℝ)^(n+1) ≤ (1/2:ℝ)^n := by
    rw [pow_succ]
    have hp : 0 ≤ (1/2:ℝ)^n := by positivity
    linarith only [hp]
  exact ⟨_,_,ha.1,ha.2,hl,hu,hg.trans he⟩

/-- A span no wider than a rank-`n` gap meets at most one branch with
positive increment at each of the first `n` levels. -/
theorem V_increment (n : ℕ) {x y : ℝ} (hxy : x≤y) (hspan : y-x ≤ 2*(1/4:ℝ)^n) :
    V y - V x ≤ (1/2:ℝ)^n := by
  induction n generalizing x y with
  | zero =>
    simp only [pow_zero]
    linarith only [(V_cdf.bounds y).2,(V_cdf.bounds x).1]
  | succ n ih =>
    have hsmall : y-x ≤ 1/2 := by
      have hp : (1/4:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [pow_succ] at hspan
      linarith only [hp,hspan]
    rw [V_fixed y,V_fixed x]
    unfold refine
    rw [pow_succ] at hspan ⊢
    by_cases hy : y≤3/4
    · rw [V_cdf.left (4*y-3) (by linarith),V_cdf.left (4*x-3) (by linarith)]
      have hb := ih (x:=4*x) (y:=4*y) (by linarith) (by linarith only [hspan])
      linarith only [hb]
    · have hx : 1/4≤x := by linarith only [lt_of_not_ge hy,hsmall]
      rw [V_cdf.right (4*y) (by linarith),V_cdf.right (4*x) (by linarith)]
      have hb := ih (x:=4*x-3) (y:=4*y-3) (by linarith) (by linarith only [hspan])
      linarith only [hb]

theorem V_abs_increment (n : ℕ) {x y : ℝ} (h : |y-x| ≤ 2*(1/4:ℝ)^n) :
    |V y - V x| ≤ (1/2:ℝ)^n := by
  rcases le_total x y with hxy|hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr (V_cdf.mono hxy))]
    exact V_increment n hxy ((le_abs_self _).trans h)
  · rw [abs_of_nonpos (sub_nonpos.mpr (V_cdf.mono hyx)),neg_sub]
    have hh : x-y ≤ |y-x| := by simpa only [neg_sub] using neg_le_abs (y-x)
    exact V_increment n hyx (hh.trans h)

end

end Favard.BalancedRows.FlatCompact
