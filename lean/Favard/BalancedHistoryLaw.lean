import Favard.BalancedHistoryLogs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Rational interval certificates for the normalized tilted digit probabilities. -/
namespace Favard.BalancedSchedule

def radius (x : ℚ) : ℚ := |x|^30*(31/((30:Nat).factorial*30))
theorem real_exp_enclosure {x : ℚ} (hx : |x| ≤ 1) :
    ((expLower x-radius x:ℚ):ℝ) ≤ Real.exp x ∧ Real.exp x ≤ ((expLower x+radius x:ℚ):ℝ) := by
  have h := Real.exp_bound (n:=30) (x:=(x:ℝ)) (by exact_mod_cast hx) (by decide)
  have hh := abs_le.mp h
  have hcast : ((expLower x:ℚ):ℝ) = ∑ i ∈ Finset.range 30, (x:ℝ)^i/i.factorial := by
    unfold expLower
    push_cast
    rfl
  have her : ((radius x:ℚ):ℝ) = |(x:ℝ)| ^ 30 * ((↑(30+1:Nat):ℝ) / (↑(30:Nat).factorial * (30:ℝ))) := by
    unfold radius; push_cast; norm_num
  push_cast
  rw [hcast,her]
  constructor <;> linarith

structure PowerBox where
  lo : ℚ
  hi : ℚ
  deriving Inhabited

def PowerBox.Valid (b : PowerBox) (q : ℚ) (i : ℤ) : Prop :=
  0 ≤ b.lo ∧ 0 ≤ b.hi ∧ b.lo^192 ≤ q^i ∧ q^i ≤ b.hi^192
instance (b : PowerBox) (q : ℚ) (i : ℤ) : Decidable (b.Valid q i) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem PowerBox.sound {b : PowerBox} {q : ℚ} {i : ℤ} (hq : 0 < q) (h : b.Valid q i) :
    (b.lo:ℝ) ≤ (q:ℝ)^((i:ℝ)/192) ∧ (q:ℝ)^((i:ℝ)/192) ≤ (b.hi:ℝ) := by
  obtain ⟨hl,hu,h₁,h₂⟩ := h
  have hq' : (0:ℝ) ≤ q := by exact_mod_cast hq.le
  have hroot : ((q:ℝ)^((i:ℝ)/192))^(192:Nat) = (q:ℝ)^i := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq']
    rw [show (i:ℝ)/192 * (↑(192:Nat):ℝ) = (i:ℝ) by ring,Real.rpow_intCast]
  constructor
  · apply (pow_le_pow_iff_left₀ (by exact_mod_cast hl) (Real.rpow_nonneg hq' _) (by decide : 192 ≠ 0)).mp
    rw [hroot]; exact_mod_cast h₁
  · apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hq' _) (by exact_mod_cast hu) (by decide : 192 ≠ 0)).mp
    rw [hroot]; exact_mod_cast h₂

structure LawBox where
  a : PowerBox
  c : PowerBox
  b : PowerBox
  deriving Inhabited

def weight {α : Type*} [Semiring α] (a c b : α) : α := 10*a+20+4*c+6*b
def squares {α : Type*} [Semiring α] (a c b : α) : α := 4*(50*a^2+100+8*c^2+36*b^2)

def psiLower (law : Law) : ℚ := (law.psiLo:ℚ)/Q-1
def psiUpper (law : Law) : ℚ := (law.psiHi:ℚ)/Q-1
def dLower (law : Law) : ℚ := (law.d:ℚ)/Q

def LawBox.Valid (b : LawBox) (i : ℤ) (law : Law) : Prop :=
  b.a.Valid (1/2) i ∧ b.c.Valid (5/4) i ∧ b.b.Valid (5/3) i ∧
  |psiLower law| ≤ 1 ∧ |psiUpper law| ≤ 1 ∧ |-2*dLower law| ≤ 1 ∧
  expLower (psiLower law)+radius (psiLower law) ≤ weight b.a.lo b.c.lo b.b.lo / 40 ∧
  weight b.a.hi b.c.hi b.b.hi / 40 ≤ expLower (psiUpper law)-radius (psiUpper law) ∧
  squares b.a.hi b.c.hi b.b.hi / (weight b.a.lo b.c.lo b.b.lo)^2 ≤
    expLower (-2*dLower law)-radius (-2*dLower law)
instance (b : LawBox) (i : ℤ) (law : Law) : Decidable (b.Valid i law) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

noncomputable def psi (i : ℤ) : ℝ :=
  Real.log (weight ((1/2:ℝ)^((i:ℝ)/192)) ((5/4:ℝ)^((i:ℝ)/192)) ((5/3:ℝ)^((i:ℝ)/192))/40)

noncomputable def decay (i : ℤ) : ℝ :=
  let a := (1/2:ℝ)^((i:ℝ)/192)
  let c := (5/4:ℝ)^((i:ℝ)/192)
  let b := (5/3:ℝ)^((i:ℝ)/192)
  (-Real.log (squares a c b/(weight a c b)^2))/2

theorem LawBox.sound {b : LawBox} {i : ℤ} {law : Law} (h : b.Valid i law) :
    (psiLower law:ℝ) ≤ psi i ∧ psi i ≤ (psiUpper law:ℝ) ∧ (dLower law:ℝ) ≤ decay i := by
  obtain ⟨ha,hc,hb,hl,hu,hd,hLo,hHi,hD⟩ := h
  let A := (1/2:ℝ)^((i:ℝ)/192)
  let C := (5/4:ℝ)^((i:ℝ)/192)
  let B := (5/3:ℝ)^((i:ℝ)/192)
  have ha' : (b.a.lo:ℝ) ≤ A ∧ A ≤ (b.a.hi:ℝ) := by simpa [A] using PowerBox.sound (b:=b.a) (by norm_num) ha
  have hc' : (b.c.lo:ℝ) ≤ C ∧ C ≤ (b.c.hi:ℝ) := by simpa [C] using PowerBox.sound (b:=b.c) (by norm_num) hc
  have hb' : (b.b.lo:ℝ) ≤ B ∧ B ≤ (b.b.hi:ℝ) := by simpa [B] using PowerBox.sound (b:=b.b) (by norm_num) hb
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hp : 0 < weight A C B := by unfold weight; positivity
  have hlow : (weight b.a.lo b.c.lo b.b.lo:ℝ) ≤ weight A C B := by
    unfold weight; linarith only [ha'.1,hb'.1,hc'.1]
  have hhigh : weight A C B ≤ (weight b.a.hi b.c.hi b.b.hi:ℝ) := by
    unfold weight; linarith only [ha'.2,hb'.2,hc'.2]
  have hlo' : 0 < (weight b.a.lo b.c.lo b.b.lo:ℝ) := by
    unfold weight
    have h₁ : (0:ℝ) ≤ b.a.lo := by exact_mod_cast ha.1
    have h₂ : (0:ℝ) ≤ b.c.lo := by exact_mod_cast hc.1
    have h₃ : (0:ℝ) ≤ b.b.lo := by exact_mod_cast hb.1
    positivity
  have hs : squares A C B ≤ (squares b.a.hi b.c.hi b.b.hi:ℝ) := by unfold squares; gcongr <;> first | assumption | exact ha'.2 | exact hc'.2 | exact hb'.2
  have hLo' : ((expLower (psiLower law)+radius (psiLower law):ℚ):ℝ) ≤ (weight b.a.lo b.c.lo b.b.lo:ℝ)/40 := by
    unfold weight; exact_mod_cast hLo
  have hHi' : (weight b.a.hi b.c.hi b.b.hi:ℝ)/40 ≤ ((expLower (psiUpper law)-radius (psiUpper law):ℚ):ℝ) := by
    unfold weight; exact_mod_cast hHi
  have hD' : (squares b.a.hi b.c.hi b.b.hi:ℝ)/(weight b.a.lo b.c.lo b.b.lo:ℝ)^2 ≤
      ((expLower (-2*dLower law)-radius (-2*dLower law):ℚ):ℝ) := by
    unfold squares weight; exact_mod_cast hD
  change _ ≤ Real.log (weight A C B/40) ∧ Real.log (weight A C B/40) ≤ _ ∧ _ ≤ -Real.log (squares A C B/(weight A C B)^2)/2
  refine ⟨(Real.le_log_iff_exp_le (by positivity)).mpr (((real_exp_enclosure hl).2.trans hLo').trans (by gcongr)),
    (Real.log_le_iff_le_exp (by positivity)).mpr ((show weight A C B/40 ≤ _ by gcongr).trans (hHi'.trans (real_exp_enclosure hu).1)),?_⟩
  have hpos : 0 < squares A C B := by unfold squares; positivity
  have hCmp : squares A C B/(weight A C B)^2 ≤ (squares b.a.hi b.c.hi b.b.hi:ℝ)/(weight b.a.lo b.c.lo b.b.lo:ℝ)^2 :=
    div_le_div₀ (hpos.le.trans hs) hs (by positivity) (pow_le_pow_left₀ hlo'.le hlow 2)
  have hlog := (Real.log_le_iff_le_exp (div_pos hpos (sq_pos_of_pos hp))).mpr
    (hCmp.trans (hD'.trans (real_exp_enclosure hd).1))
  push_cast at hlog
  linarith

end Favard.BalancedSchedule
