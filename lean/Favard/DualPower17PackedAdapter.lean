import Favard.DualPower17ScalarPacket
import Favard.DualPower17ScalarEval

/-! A checked packed product supplies the same exact scalar comparisons. -/
namespace Favard.DualPower17

open DualRows PackedLanes

theorem scalarCoefficientPacket_of_packed {r : Template} {low high n : ℕ} {e : ℤ}
    (hn : n ≤ 256) (h : coefficientPacketOK r low high n e = true) :
    scalarCoefficientPacketOK r low high n e = true := by
  have q (j : ℕ) (_ : j < n) : ratio r (e+j) < 2^packetWidth :=
    (Nat.mod_lt _ (by decide : 0 < (2:ℕ)^32)).trans (by decide)
  have w (j : ℕ) (_ : j < n) : cellWeight r ((e+j)/4) < 2^packetWidth := by
    unfold cellWeight
    split
    · exact (Nat.mod_lt _ (by decide : 0 < (2:ℕ)^32)).trans (by decide)
    · decide
  have c (j : ℕ) (_ : j < n) : coefficientLimb low high (e+j) < 2^packetWidth := by
    unfold coefficientLimb limb
    have h₁ := Nat.mod_lt (low >>> (32*edgeAbs (e+j))) (by decide : 0 < (2:ℕ)^32)
    have h₂ := Nat.mod_lt (high >>> (32*edgeAbs (e+j))) (by decide : 0 < (2:ℕ)^32)
    unfold packetWidth
    omega
  have hc : coefficientPacket low high n e =
      pack packetWidth n (fun j => coefficientLimb low high (e+j)) := by
    change signedLimbPacket packetWidth n low e + 2^32*signedLimbPacket packetWidth n high e = _
    rw [signedLimbPacket_eq _ (by decide) hn, signedLimbPacket_eq _ (by decide) hn,
      pack_scale, pack_add]
    rfl
  unfold scalarCoefficientPacketOK scalarCoefficientTest
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  apply decide_eq_true
  rw [signedRatioPacket_eq _ _ (by decide) hn, edgeWeightPacket_eq _ _ (by decide) hn,
    hc, lane_pack q hi', lane_pack w hi', lane_pack c hi']
  exact coefficientPacket_sound hn h hi'

theorem scalarCoefficientPacketLite_of_packed {r : Template} {low high n : ℕ} {e : ℤ}
    (hn : n ≤ 256) (h : coefficientPacketOK r low high n e = true) :
    scalarCoefficientPacketOKLite r low high n e = true :=
  scalarCoefficientPacket_of_packed hn h

#print axioms scalarCoefficientPacket_of_packed

end Favard.DualPower17
