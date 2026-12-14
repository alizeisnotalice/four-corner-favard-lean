import Mathlib.Tactic

/-! Exact integer arithmetic for the 38-layer balanced endpoint schedule.
Law entries are directed lower/upper enclosures for 1+ψ and a lower enclosure for d,
with common denominator Q. Moment entries enclose log ρ above on the same mesh.
Stage values in the source table have denominator 10^9. -/
namespace Favard.BalancedSchedule

def Q : Nat := 100000000000000
def billionth : Nat := 100000
def millionth : Nat := 100000000
structure Law where
  psiLo : Nat
  psiHi : Nat
  d : Nat
  deriving Inhabited
structure Zone where
  eta : Nat
  logRho : Nat
structure Stage where
  shortOpp : Nat
  longOpp : Nat
  short : Nat
  long : Nat
structure Layer where
  left : Nat
  right : Nat
  policies : Array (Nat × Nat)
  stages : List Stage
  total : Nat

def ceilDiv (a b : Nat) : Nat := (a+b-1)/b

def magnitude (h : Nat) : Nat := #[144,120,72,0][h]!
def upperNu (z : Zone) (h : Nat) : Nat := #[29*Q/100,6*Q/25,3*Q/20,z.eta][h]!

/-- A common crossing time for the short tail and, when requested, the long tail.
All upper costs are rounded upward. The second crossing time is clipped at zero. -/
def lineCap (op : Array Law) (logs : Array (Array Nat)) (z : Zone)
    (left h code : Nat) (long : Bool) : Option Nat := do
  let law ← op[h]?
  let nu := upperNu z h
  guard (0 < nu && nu < law.d && left ≤ 1000000)
  let (a,v) ←
    if code = 0 then pure (0, nu)
    else if code = 1 then pure ((1000000-left)*millionth,0)
    else do
      guard (4 ≤ code && code ≤ 12 && h < 3)
      let row ← logs[h]?
      let val ← row[code-4]?
      pure (ceilDiv ((1000000-left)*millionth) code, ceilDiv val code)
  guard (2*a < Q)
  let t₁ := ceilDiv ((Q/2-a)*Q) (v+law.d)
  let t₂ := ceilDiv ((1000*Q-1033*(law.d+nu)-2000*a)*Q) (1000*(2*v+law.d-nu))
  let t := if long then max t₁ t₂ else t₁
  return a+ceilDiv (v*t) Q

def checkDirection (i h X old cap cut d : Nat) (current previous opposing : Law) : Bool :=
  let k := i+magnitude h-1
  let hi := k*current.psiHi+opposing.psiHi
  let lo := (k+1)*previous.psiLo
  let diff := hi-lo
  0 < k && lo < hi &&
    ((k+1)*old+cap)*1000*d+diff*cut < k*X*1000*d

/-- Checks both recurrences (10), and then checks the endpoint total in §5. -/
def checkStages (op : Array Law) (caps : Array (Nat × Nat)) (z : Zone) (layer : Layer) :
    Nat → Law → Nat → Nat → List Law → List Stage → Bool
  | i, _, _, Y, [], [] =>
      i == 193 && layer.total ≤ 999000993 &&
        1000*(5*Y+layer.right*millionth)+1033*z.logRho < 5000*(layer.total*billionth)
  | i, prev, S₀, Y₀, current::laws, st::stages => Id.run do
      let S := st.short*billionth
      let Y := st.long*billionth
      let numerator := Q/2+S
      let shortCut := 1000*numerator
      let longCut := max shortCut (2000*numerator-1033*current.d)
      if current.d = 0 then return false
      let good := if i = 0 then
          st.shortOpp == 3 && st.longOpp == 3 &&
          z.eta*shortCut < 1000*current.d*S && z.eta*longCut < 1000*current.d*Y
        else
          st.shortOpp < 4 && st.longOpp < 4 &&
          checkDirection i st.shortOpp S S₀ caps[st.shortOpp]!.1 shortCut current.d
            current prev op[st.shortOpp]! &&
          checkDirection i st.longOpp Y Y₀ caps[st.longOpp]!.2 longCut current.d
            current prev op[st.longOpp]!
      if !good then return false
      return checkStages op caps z layer (i+1) current S Y laws stages
  | _, _, _, _, _, _ => false

def checkLayer (laws : List Law) (op : Array Law) (logs : Array (Array Nat)) (z : Zone) (l : Layer) : Bool :=
  (do
    guard (op.size == 4 && logs.size == 4 && l.policies.size == 4)
    let mut caps := #[]
    for h in [0:4] do
      let (sc,lc) ← l.policies[h]?
      let s ← lineCap op logs z l.left h sc false
      let y ← lineCap op logs z l.left h lc true
      caps := caps.push (s,y)
    return checkStages op caps z l 0 default 0 0 laws l.stages).getD false

def checkPartition : Nat → List Layer → Bool
  | endpoint, [] => endpoint == 1000000
  | endpoint, l::ls => endpoint == l.left && l.left < l.right && checkPartition l.right ls

end Favard.BalancedSchedule
