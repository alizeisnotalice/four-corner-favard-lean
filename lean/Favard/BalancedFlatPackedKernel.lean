import Favard.BalancedFlatPackets

/-! Executable word arithmetic for the finite lower and upper envelope checks. -/
namespace Favard.BalancedRows.FlatLanes

def base : Nat := 2^80
def guard : Nat := 2^79

def pack : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + base * pack n (fun j => f (j+1))

def laneMask (n : Nat) : Nat := (1 <<< (80*n)) - 1

def guards (n : Nat) : Nat := guard * (laneMask n / (base-1))

def digit (w j : Nat) : Nat := (w / base^j) % base

/-- Extract consecutive lanes with fixed source stride from a clipped source
word. The input digit width can be smaller than the comparison lane width. -/
def gather (stride step : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, w => (w % stride) + base*gather stride step n (w / stride^step)

/-- Read the same low-endian stream in the opposite output order. -/
def gatherReverse (stride step : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n+1, w, acc => gatherReverse stride step n (w / stride^step) (w % stride + base*acc)

def inputBase : Nat := 2^40
def wordBase : Nat := inputBase^64

def readWords (w : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | first, n+1 => w first % wordBase + wordBase*readWords w (first+1) n

def readForward (w : Nat → Nat) (start step n : Nat) : Nat :=
  let skip := start % 64
  let words := (skip+step*(n-1))/64+1
  gather inputBase step n (readWords w (start/64) words / inputBase^skip)

def readBackward (w : Nat → Nat) (first step n : Nat) : Nat :=
  let last := first-step*(n-1)
  let skip := last%64
  let peak := skip+step*(n-1)
  let raw := readWords w (last/64) (peak/64+1)
  gatherReverse inputBase step n (raw / inputBase^skip) 0

def packedEdge (R : Nat) (w : Nat → Nat) (start : Int) (n : Nat) : Nat :=
  let last := start+4*((n-1 : Nat):Int)
  if (R:Int) ≤ start ∨ last < -(R:Int) then 0
  else if 0 ≤ start ∧ last < (R:Int) then readForward w start.toNat 4 n
  else if -(R:Int) ≤ start ∧ last < 0 then readBackward w (-1-start).toNat 4 n
  else pack n (fun j => edge R (packetOrdinate w) (start+4*(j:Int)))

def compare (n a b : Nat) : Bool :=
  let g := guards n
  ((b+g-a) &&& g) == g

def packedMin (n a b : Nat) : Nat :=
  let g := guards n
  let select := (((b+g-a) &&& g) / guard) * (base-1)
  let reject := laneMask n - select
  (a &&& select) + (b &&& reject)

def packedMax (n a b : Nat) : Nat := a + b - packedMin n a b

def packMinAt (n : Nat) (v : Int → Nat) (f : Nat → Int) : Nat → Nat
  | 0 => pack n (fun j => v (f j))
  | d+1 => packedMin n (packMinAt n v f d) (pack n (fun j => v (f j+(d+1:Nat))))

def packedLowerNum (r : Row) (v : Nat → Nat) (start n : Nat) : Nat :=
  (digitList.map (fun d => digitWeight d * packMinAt n (edge r.R v)
    (fun j => 4*((start+j:Nat):Int)+boxLeft r d) (boxRight r d + 3 - boxLeft r d).toNat)).sum

def packedLowerCompare (r : Row) (v : Nat → Nat) (start n : Nat) : Bool :=
  compare n (10*(1000000-r.ppm) * pack n (fun j => v (start+j)))
    (1000000 * packedLowerNum r v start n)

def packMaxAt (n : Nat) (v : Int → Nat) (f : Nat → Int) : Nat → Nat
  | 0 => pack n (fun j => v (f j))
  | d+1 => packedMax n (packMaxAt n v f d) (pack n (fun j => v (f j+(d+1:Nat))))

def packedUpperNum (r : Row) (v : Nat → Nat) (start n : Nat) : Nat :=
  (digitList.map (fun d => digitWeight d * packMaxAt n (edge r.R v)
    (fun j => 4*((start+j:Nat):Int)+boxLeft r d) (boxRight r d + 3 - boxLeft r d).toNat)).sum

def packedUpperCompare (r : Row) (v : Nat → Nat) (start n : Nat) : Bool :=
  compare n (1000000 * packedUpperNum r v start n)
    (10*(1000000+r.ppm)*pack n (fun j => v (start+j)))

def packedPositive (r : Row) (v : Nat → Nat) (upper : Bool) (start n : Nat) : Bool :=
  compare n (pack n (fun j => if upper || decide (8*(start+j) < 7*r.R) then 1 else 0))
    (pack n (fun j => v (start+j)))

def packetBand (upper : Bool) (R : Nat) (w : Nat → Nat) (start : Int) (n : Nat) : Nat → Nat
  | 0 => packedEdge R w start n
  | d+1 =>
    (if upper then packedMax else packedMin) n (packetBand upper R w start n d)
      (packedEdge R w (start+(d+1:Nat)) n)

def balancedPacketBand (upper : Bool) (R : Nat) (w : Nat → Nat) (start : Int)
    (n d : Nat) : Nat :=
  let merge := (if upper then packedMax else packedMin) n
  match d with
  | 3 => merge (packetBand upper R w start n 1) (packetBand upper R w (start+2) n 1)
  | 4 => merge (packetBand upper R w start n 1) (packetBand upper R w (start+2) n 2)
  | 5 => merge (packetBand upper R w start n 2) (packetBand upper R w (start+3) n 2)
  | _ => packetBand upper R w start n d

def packetNum (r : Row) (w : Nat → Nat) (start n : Nat) (upper : Bool) : Nat :=
  (digitList.map (fun d => digitWeight d *
    balancedPacketBand upper r.R w (4*(start:Int)+boxLeft r d) n
      (boxRight r d + 3 - boxLeft r d).toNat)).sum

def fastPackedCompare (r : Row) (w : Nat → Nat) (start n : Nat) (upper : Bool) : Bool :=
  let u := 1000000 * packetNum r w start n upper
  let v := readForward w start 1 n
  if upper then compare n u (10*(1000000+r.ppm)*v)
  else compare n (10*(1000000-r.ppm)*v) u

def fastPackedPositive (r : Row) (w : Nat → Nat) (start n : Nat) (upper : Bool) : Bool :=
  let required := if upper then n else min n ((7*r.R+7)/8-start)
  compare n (laneMask required/(base-1)) (readForward w start 1 n)

end Favard.BalancedRows.FlatLanes
