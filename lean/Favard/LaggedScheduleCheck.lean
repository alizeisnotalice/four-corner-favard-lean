import Favard.BalancedHistoryLaw
import Favard.BalancedHistoryStageSound

/-! Exact arithmetic of the six-layer schedule in the delayed coordinates. -/

namespace Favard.LaggedSchedule
open BalancedSchedule

abbrev eta : Nat := 910000000000
abbrev logRho : Nat := 83290912300000

def nu (h : Nat) : Nat := #[23600000000000,20100000000000,14300000000000,eta][h]!

def weight {R : Type*} [Semiring R] (a b : R) : R := a+2+b
def squares {R : Type*} [Semiring R] (a b : R) : R := 2*a^2+4+2*b^2

structure DelayedLawBox where
  a : PowerBox
  b : PowerBox
  deriving Inhabited

def DelayedLawBox.Valid (b : DelayedLawBox) (i : ℤ) (law : Law) : Prop :=
  b.a.Valid (1/2) i ∧ b.b.Valid (3/2) i ∧
  |psiLower law| ≤ 1 ∧ |psiUpper law| ≤ 1 ∧ |-2*dLower law| ≤ 1 ∧
  expLower (psiLower law)+radius (psiLower law) ≤ weight b.a.lo b.b.lo / 4 ∧
  weight b.a.hi b.b.hi / 4 ≤ expLower (psiUpper law)-radius (psiUpper law) ∧
  squares b.a.hi b.b.hi / (weight b.a.lo b.b.lo)^2 ≤
    expLower (-2*dLower law)-radius (-2*dLower law)

instance (b : DelayedLawBox) (i : ℤ) (law : Law) : Decidable (b.Valid i law) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def laggedLongCut (S d : Nat) : Nat := max (cutShort S) (2000*(Q/2+S)-1200*d)

/-- An integer witness for the affine upper line and the chosen crossing time.
All four entries use the denominator `Q`. -/
structure CapWitness where
  a : Nat
  v : Nat
  time : Nat
  cost : Nat
  deriving Inhabited

def policy (l : Layer) (h : Nat) (isLong : Bool) : Nat :=
  if isLong then l.policies[h]!.2 else l.policies[h]!.1

def capWitness (logs : Array (Array Nat)) (d left h code : Nat) (isLong : Bool) : CapWitness :=
  let a := if code = 0 then 0 else ceilDiv ((1000000-left)*millionth) code
  let v := if code = 0 then nu h else ceilDiv ((logs[h]!)[code-4]!) code
  let short := ceilDiv ((Q/2-a)*Q) (v+d)
  let long := ceilDiv ((1000*Q-1200*(d+nu h)-2000*a)*Q) (1000*(2*v+d-nu h))
  let time := if isLong then max short long else short
  ⟨a,v,time,a+ceilDiv (v*time) Q⟩

def capCheck (logs : Array (Array Nat)) (d left h code : Nat) (isLong : Bool) : Bool :=
  let w := capWitness logs d left h code isLong
  0 < nu h && nu h < d && left ≤ 1000000 &&
  (code = 0 || (4 ≤ code && code ≤ 12 && h < 3)) &&
  2*w.a < Q && Q*Q ≤ 2*w.a*Q+2*(w.v+d)*w.time &&
  (!isLong || 1000*(Q*Q+nu h*w.time) ≤
    2000*(w.a*Q+w.v*w.time)+1200*(d+nu h)*Q+1000*d*w.time) &&
  w.a*Q+w.v*w.time ≤ w.cost*Q

def getStage (l : Layer) (i : Nat) : Stage := l.stages[i]?.getD ⟨0,0,0,0⟩

def stageCheck (laws : Array Law) (op : Array Law) (logs : Array (Array Nat))
    (l : Layer) (i : Nat) : Bool :=
  let s := getStage l i
  let p := getStage l (i-1)
  let d := laws[i]!.d
  let S := s.short*billionth
  let Y := s.long*billionth
  let sc := cutShort S
  let lc := laggedLongCut S d
  let cap (h : Nat) (isLong : Bool) := (capWitness logs op[h]!.d l.left h (policy l h isLong) isLong).cost
  0 < d && if i = 0 then
    s.shortOpp = 3 && s.longOpp = 3 && eta*sc < 1000*d*S && eta*lc < 1000*d*Y
  else
    s.shortOpp < 4 && s.longOpp < 4 &&
    1 < i+magnitude s.shortOpp && 1 < i+magnitude s.longOpp &&
    checkDirection i s.shortOpp S (p.short*billionth) (cap s.shortOpp false) sc d
      laws[i]! laws[i-1]! op[s.shortOpp]! &&
    checkDirection i s.longOpp Y (p.long*billionth) (cap s.longOpp true) lc d
      laws[i]! laws[i-1]! op[s.longOpp]!

def terminalCheck (l : Layer) : Bool :=
  l.stages.length == 193 && l.total ≤ 999000956 &&
    1000*(5*(getStage l 192).long*billionth+l.right*millionth)+1200*logRho < 5000*l.total*billionth

end Favard.LaggedSchedule
