import Mathlib.Data.Int.Basic

/-! Executable certificate for the finite spatial moment rows. All arithmetic
is exact. A proposed ratio and a positive weight are packed as 32-bit limbs. -/
namespace Favard.DualRows

structure Template where
  R : ℕ
  D : ℕ  -- coarse knot spacing, in units of 1/R
  A : ℕ
  B : ℕ
  ordinates : ℕ
  ratios : ℕ
  weights : ℕ

def limb (n i : ℕ) : ℕ := (n >>> (32*i)) % 4294967296
def unit : ℕ := 1000000

def edgeAbs (e : ℤ) := if 0 ≤ e then e.toNat else (-1-e).toNat
def ratio (r : Template) (e : ℤ) := limb r.ratios (edgeAbs e)
def cellWeight (r : Template) (i : ℤ) := if edgeAbs i < r.R then limb r.weights (edgeAbs i) else 1

/-- Integer-valued refined ordinates, scaled by the coarse knot spacing. -/
def knot (r : Template) (x : ℤ) : ℕ :=
  let y := x.natAbs
  if y ≥ r.R then 0 else
    let q := y / r.D
    let t := y % r.D
    (r.D-t)*limb r.ordinates q + t*limb r.ordinates (q+1)

/-- Four times the numerator interpolant at X = e. -/
def numerator (r : Template) (e : ℤ) : ℕ :=
  let t := (e%4).toNat
  (4-t)*knot r (e/4) + t*knot r (e/4+1)

def digit (r : Template) (U : ℕ) : Fin 4 → ℤ :=
  fun i => match i.val with
    | 0 => 0 | 1 => U | 2 => 3*(r.R:ℤ)-U | _ => 3*(r.R:ℤ)
abbrev Digit := Fin 4 × Fin 4

def delta (r : Template) (U : ℕ) (d : Digit) := digit r U d.1 - digit r U d.2
def lo (r : Template) (d : Digit) := min (delta r r.A d) (delta r r.B d)
def hi (r : Template) (d : Digit) := max (delta r r.A d) (delta r r.B d)

def minAt (v : ℤ → ℕ) (i : ℤ) : ℕ → ℕ
  | 0 => v i
  | k+1 => min (v (i+(k+1:ℕ))) (minAt v i k)
def maxAt (v : ℤ → ℕ) (i : ℤ) : ℕ → ℕ
  | 0 => v i
  | k+1 => max (v (i+(k+1:ℕ))) (maxAt v i k)

def lower (r : Template) (e : ℤ) (d : Digit) :=
  minAt (knot r) (e + lo r d) (hi r d - lo r d).toNat
def upper (r : Template) (i : ℤ) (d : Digit) :=
  maxAt (fun e => cellWeight r (e/4) * ratio r e ^ 3) (i-hi r d) (hi r d - lo r d).toNat

/-- Expanding the sixteen labels makes kernel evaluation independent of instance search. -/
def sum16 (v : Digit → ℕ) :=
  v (0,0)+v (0,1)+v (0,2)+v (0,3)+v (1,0)+v (1,1)+v (1,2)+v (1,3)+
  v (2,0)+v (2,1)+v (2,2)+v (2,3)+v (3,0)+v (3,1)+v (3,2)+v (3,3)

def ratioOK (r : Template) (e : ℤ) : Bool :=
  let v := ratio r e
  decide (unit * numerator r e ≤ v * sum16 (lower r e) ∧
    unit * numerator r (e+1) ≤ v * sum16 (lower r (e+1)))
def dualOK (r : Template) (i : ℤ) : Bool :=
  decide (2000 * sum16 (upper r i) ≤ 2309 * 16 * unit^3 * cellWeight r i)

def checkRange (test : ℕ → Bool) (lo n : ℕ) := (List.range n).all (fun k => test (lo+k))

def posTest (r : Template) (k : ℕ) := decide (0 < knot r k ∧ 0 < cellWeight r k)
def edgeTest (r : Template) (k : ℕ) := ratioOK r k && ratioOK r (-(k:ℤ)-1)
def cellTest (r : Template) (k : ℕ) := dualOK r k && dualOK r (-(k:ℤ)-1)
def checkedBlocks (t : ℕ → Bool) : ℕ → Prop
  | 0 => True
  | n+1 => checkedBlocks t n ∧ checkRange t (32*n) 32 = true

structure Checked (r : Template) : Prop where
  size : 0 < r.R ∧ r.R%32 = 0
  range : r.R ≤ r.A ∧ r.A < r.B ∧ 2*r.B ≤ 3*r.R
  positive : checkedBlocks (posTest r) (r.R/32)
  edges : checkedBlocks (edgeTest r) (4*r.R/32)
  cells : checkedBlocks (cellTest r) (r.R/32)
end Favard.DualRows
