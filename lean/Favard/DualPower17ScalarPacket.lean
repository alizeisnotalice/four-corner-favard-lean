import Favard.DualPower17BlockAssembly

/-! Exact scalar checks on an extracted packet, with imports shared by every row. -/
noncomputable section

namespace Favard.DualPower17

open DualRows PackedLanes Set MeasureTheory

def scalarCoefficientTest (n q w c : ℕ) : Bool :=
  (List.range n).all fun i => decide
    (tangentNumerator unit (lane packetWidth q i) * lane packetWidth w i ≤
      (8*unit^3) * lane packetWidth c i)

def scalarCoefficientPacketOK (r : Template) (low high n : ℕ) (e : ℤ) : Bool :=
  scalarCoefficientTest n (signedRatioPacket packetWidth n r e)
    (edgeWeightPacket packetWidth n r e) (coefficientPacket low high n e)

def vertexRatioPacketOK (r : Template) (nodes n : ℕ) (e : ℤ) : Bool :=
  vertexVec r nodes (n+1) e && edgeBoundVec r nodes n e

theorem vertexRatioPacket_sound {r : Template} {nodes n : ℕ} {e : ℤ}
    (hD : 0 < r.D) (hD' : r.D ≤ 2^32) (hab : r.A ≤ r.B)
    (h : vertexRatioPacketOK r nodes n e = true) {i : ℕ} (hi : i < n) :
    ratioOK r (e+i) = true := by
  unfold vertexRatioPacketOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hv,he⟩ := h
  apply ratioOK_from_vertices r (vertexBound nodes) (e+i)
  · exact vertexVec_sound hD hD' hab hv (i := i) (by omega)
  · simpa only [Nat.cast_succ, add_assoc] using
      vertexVec_sound hD hD' hab hv (i := i+1) (by omega)
  · exact edgeBoundVec_sound he hi

theorem scalarCoefficientPacket_sound {r : Template} {low high n : ℕ} {e : ℤ}
    (hn : n ≤ 256) (h : scalarCoefficientPacketOK r low high n e = true)
    {i : ℕ} (hi : i < n) :
    tangentNumerator unit (ratio r (e+i)) * cellWeight r ((e+i)/4) ≤
      (8*unit^3) * coefficientLimb low high (e+i) := by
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
  unfold scalarCoefficientPacketOK scalarCoefficientTest at h
  have hh := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))
  rwa [signedRatioPacket_eq _ _ (by decide) hn, edgeWeightPacket_eq _ _ (by decide) hn,
    hc, lane_pack q hi, lane_pack w hi, lane_pack c hi] at hh

structure TangentScalarChecked (r : Template) (nodes bound low high : ℕ) : Prop where
  size : 0 < r.R ∧ r.R % 128 = 0
  spacing : 0 < r.D ∧ r.D ≤ 2^32
  range : r.R ≤ r.A ∧ r.A < r.B ∧ 2*r.B ≤ 3*r.R
  width : ∀ d : Digit, 128+(hi r d-lo r d).toNat ≤ 256
  bound_ok : bound ≤ 200000
  positive : PacketProofs (fun k => checkRange (posTest r) (128*k) 128 = true) (r.R/128)
  ratio : PacketProofs (fun k => vertexRatioPacketOK r nodes 128 (128*k) = true) (4*r.R/128)
  coefficients : PacketProofs (fun k => scalarCoefficientPacketOK r low high 128 (128*k) = true)
    (4*r.R/128)
  cells : PacketProofs (fun k => tangentCellPacketOK r low high bound 128 (128*k) = true) (r.R/128)

theorem TangentScalarChecked.inverseMoment {r : Template} {nodes bound low high : ℕ}
    (hc : TangentScalarChecked r nodes bound low high)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ {z : ℝ | (r.R:ℝ)*(3*z) ∈ Icc (r.A:ℝ) (r.B:ℝ)}, ∀ b : ℕ,
      IntegrableOn (fun x => (frozenTail b z x)⁻¹^(17/8:ℝ)) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail b z x)⁻¹^(17/8:ℝ)) ≤ C*((bound:ℝ)/100000)^b := by
  have hsize := hc.size.2
  have hgeom : TangentGeometry r := by
    refine ⟨hc.size.1,hc.range,?_⟩
    intro j hj
    have hp := packetProofs_at hc.positive (k := j/128) (by omega)
    have ht := List.all_eq_true.mp hp (j%128) (List.mem_range.mpr (by omega))
    have hidx : 128*(j/128)+j%128 = j := by omega
    rw [hidx] at ht
    exact of_decide_eq_true ht
  refine inverseMoment_of_finite_checks (low := low) (high := high) hgeom ?_ ?_ ?_ hε hε'
  · intro j hj
    have hp := packetProofs_at hc.ratio (k := j/128) (by omega)
    have ht := vertexRatioPacket_sound hc.spacing.1 hc.spacing.2 hc.range.2.1.le hp
      (i := j%128) (by omega)
    have hidx : 128*((j/128:ℕ):ℤ)+((j%128:ℕ):ℤ) = j := by omega
    simpa only [hidx] using ht
  · intro j hj
    have hp := packetProofs_at hc.coefficients (k := j/128) (by omega)
    have ht := scalarCoefficientPacket_sound (by decide : (128:ℕ)≤256) hp
      (i := j%128) (by omega)
    have hidx : 128*((j/128:ℕ):ℤ)+((j%128:ℕ):ℤ) = j := by omega
    simpa only [hidx] using ht
  · intro j hj
    have hp := packetProofs_at hc.cells (k := j/128) (by omega)
    have hs : ((128:ℤ)*((j/128:ℕ):ℤ)).toNat+128 ≤ r.R := by omega
    have ht := tangentCellPacket_sound hc.range.2.1.le hc.bound_ok (by positivity)
      (by decide : (128:ℕ)≤256) hs hc.width hp (i := j%128) (by omega)
    have hidx : 128*((j/128:ℕ):ℤ)+((j%128:ℕ):ℤ) = j := by omega
    simpa only [hidx] using ht

#print axioms TangentScalarChecked.inverseMoment

end Favard.DualPower17
