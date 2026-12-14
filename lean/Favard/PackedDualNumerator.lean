import Favard.DualRowsReflect
import Favard.DualRowsSegments

/-! The quarter-grid numerators are the original affine pieces at finer spacing. -/

namespace Favard.DualRows

def quarterKnotTemplate (r : Template) : Template := { r with R := 4*r.R, D := 4*r.D }

private theorem knot_nat_closed (r : Template) (hDiv : r.D ∣ r.R)
    (hEnd : limb r.ordinates (r.R/r.D) = 0) {q : Nat} (hq : q ≤ r.R) :
    knot r (q:Int) = (r.D-q%r.D)*limb r.ordinates (q/r.D) +
      (q%r.D)*limb r.ordinates (q/r.D+1) := by
  rcases lt_or_eq_of_le hq with hlt|rfl
  · simp [knot, show ¬ r.R ≤ q by omega]
  · simp [knot, hEnd, Nat.mod_eq_zero_of_dvd hDiv]

private theorem knot_next_same_piece (r : Template) (hD : 0 < r.D) (hDiv : r.D ∣ r.R)
    (hEnd : limb r.ordinates (r.R/r.D) = 0) {q : Nat} (hq : q < r.R) :
    knot r ((q+1:Nat):Int) = (r.D-(q%r.D+1))*limb r.ordinates (q/r.D) +
      (q%r.D+1)*limb r.ordinates (q/r.D+1) := by
  have ht := Nat.mod_lt q hD
  have hq' := Nat.mod_add_div q r.D
  have he : q+1 = (q%r.D+1)+r.D*(q/r.D) := by omega
  rw [knot_nat_closed r hDiv hEnd (by omega)]
  by_cases hb : q%r.D+1 < r.D
  · have hdiv : (q+1)/r.D = q/r.D := by
      conv_lhs => rw [he]
      rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hb, Nat.zero_add]
    have hmod : (q+1)%r.D = q%r.D+1 := by
      conv_lhs => rw [he]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    rw [hdiv, hmod]
  · have hb' : q%r.D+1 = r.D := by omega
    have hstep : q+1 = r.D*(q/r.D+1) := by
      rw [he, hb', Nat.mul_succ, Nat.add_comm r.D]
    have hdiv : (q+1)/r.D = q/r.D+1 := by rw [hstep, Nat.mul_div_cancel_left _ hD]
    have hmod : (q+1)%r.D = 0 := by rw [hstep, Nat.mul_mod_right]
    rw [hdiv, hmod, hb']
    simp

private theorem quarterBlend {D s t : Nat} (hs : s < D) (ht : t < 4) (u v : Nat) :
    (4-t)*((D-s)*u+s*v) + t*((D-(s+1))*u+(s+1)*v) =
      (4*D-(4*s+t))*u+(4*s+t)*v := by
  have hU : (4-t)*(D-s)+t*(D-(s+1)) = 4*D-(4*s+t) := by
    have hp : 0 < D-s := by omega
    rw [show D-(s+1) = D-s-1 by omega, Nat.mul_sub_one,
      ← Nat.add_sub_assoc (Nat.le_mul_of_pos_right t hp), ← Nat.add_mul,
      Nat.sub_add_cancel (show t ≤ 4 by omega)]
    omega
  have hV : (4-t)*s+t*(s+1) = 4*s+t := by
    rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_mul,
      Nat.sub_add_cancel (show t ≤ 4 by omega)]
  rw [← hU, ← hV]
  simp only [Nat.mul_add, Nat.add_mul]
  ac_rfl

private theorem numerator_nat_eq (r : Template) (hD : 0 < r.D) (hDiv : r.D ∣ r.R)
    (hEnd : limb r.ordinates (r.R/r.D) = 0) (n : Nat) :
    numerator r (n:Int) = knot (quarterKnotTemplate r) (n:Int) := by
  let q := n/4
  let t := n%4
  let j := q/r.D
  let s := q%r.D
  have ht : t < 4 := Nat.mod_lt _ (by decide)
  have hs : s < r.D := Nat.mod_lt q hD
  change (4-t)*knot r (q:Int) + t*knot r ((q+1:Nat):Int) =
    if 4*r.R ≤ n then 0 else
      (4*r.D-n%(4*r.D))*limb r.ordinates (n/(4*r.D)) +
      (n%(4*r.D))*limb r.ordinates (n/(4*r.D)+1)
  by_cases hq : q < r.R
  · have hq' : ¬ 4*r.R ≤ n := by dsimp [q] at hq; omega
    have hform : n = (4*s+t)+(4*r.D)*j := calc
      n = t+4*q := (Nat.mod_add_div n 4).symm
      _ = t+4*(s+r.D*j) := congrArg (fun x => t+4*x) (Nat.mod_add_div q r.D).symm
      _ = _ := by rw [Nat.mul_add, Nat.mul_assoc]; ac_rfl
    have hrem : 4*s+t < 4*r.D := by omega
    have hD' : 0 < 4*r.D := by omega
    have hdiv : n/(4*r.D) = j := by
      conv_lhs => rw [hform]
      rw [Nat.add_mul_div_left _ _ hD', Nat.div_eq_of_lt hrem, Nat.zero_add]
    have hmod : n%(4*r.D) = 4*s+t := by
      conv_lhs => rw [hform]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem]
    rw [ite_eq_right hq', hdiv, hmod, knot_nat_closed r hDiv hEnd hq.le,
      knot_next_same_piece r hD hDiv hEnd hq]
    exact quarterBlend hs ht _ _
  · have hq' : 4*r.R ≤ n := by dsimp [q] at hq; omega
    have hR : r.R ≤ q := by omega
    have hR' : r.R ≤ q+1 := by omega
    have ha : ((q:Int)+1).natAbs = q+1 := by omega
    simp [knot, hq', hR, hR', ha]

theorem numerator_eq_quarterKnot (r : Template) (hD : 0 < r.D) (hDiv : r.D ∣ r.R)
    (hEnd : limb r.ordinates (r.R/r.D) = 0) (e : Int) :
    numerator r e = knot (quarterKnotTemplate r) e := by
  by_cases he : 0 ≤ e
  · rw [← Int.toNat_of_nonneg he]
    exact numerator_nat_eq r hD hDiv hEnd e.toNat
  · rw [← numerator_reflect r e, ← knot_reflect (quarterKnotTemplate r) e,
      ← Int.toNat_of_nonneg (show 0 ≤ -e by omega)]
    exact numerator_nat_eq r hD hDiv hEnd (-e).toNat

def numeratorAffinePacket (w n : Nat) (r : Template) (e : Int) : Nat :=
  knotSpanPack w (quarterKnotTemplate r) n n e

theorem numeratorAffinePacket_eq (w n : Nat) (r : Template) (e : Int) (hw : 0 < w)
    (hD : 0 < r.D) (hDiv : r.D ∣ r.R) (hEnd : limb r.ordinates (r.R/r.D) = 0) :
    numeratorAffinePacket w n r e = PackedLanes.pack w n (fun i => numerator r (e+i)) := by
  have hD' : 0 < (quarterKnotTemplate r).D := by simp [quarterKnotTemplate, hD]
  rw [numeratorAffinePacket, knotSpanPack_eq w _ hw hD' n n e (Nat.le_refl _)]
  exact PackedLanes.pack_congr w n (fun i _ => (numerator_eq_quarterKnot r hD hDiv hEnd _).symm)

end Favard.DualRows
