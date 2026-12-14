import Favard.DualPower17Grid
import Favard.DualRowsPacked

/-! Cover every nonnegative grid index by one checked 128-lane packet. -/
noncomputable section
open MeasureTheory Set
namespace Favard.DualPower17
open DualRows

def PacketProofs (p : ℕ → Prop) : ℕ → Prop
  | 0 => True
  | n+1 => PacketProofs p n ∧ p n

theorem packetProofs_at {p : ℕ → Prop} {n k : ℕ} (h : PacketProofs p n) (hk : k<n) : p k := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hkn : k<n
    · exact ih h.1 hkn
    · have he : k=n := by omega
      subst k
      exact h.2

structure TangentChecked (r : Template) (bound low high : ℕ) : Prop where
  size : 0 < r.R ∧ r.R % 128 = 0
  spacing : 0 < r.D ∧ r.D ≤ 2^32
  range : r.R ≤ r.A ∧ r.A < r.B ∧ 2*r.B ≤ 3*r.R
  width : ∀ d : Digit, 128+(hi r d-lo r d).toNat ≤ 256
  bound_ok : bound ≤ 200000
  positive : PacketProofs (fun k => checkRange (posTest r) (128*k) 128 = true) (r.R/128)
  ratio : PacketProofs (fun k => edgeVec r 128 (128*k) = true) (4*r.R/128)
  coefficients : PacketProofs (fun k => coefficientPacketOK r low high 128 (128*k) = true) (4*r.R/128)
  cells : PacketProofs (fun k => tangentCellPacketOK r low high bound 128 (128*k) = true) (r.R/128)

theorem TangentChecked.inverseMoment {r : Template} {bound low high : ℕ}
    (hc : TangentChecked r bound low high)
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
    have ht := edgeVec_sound hc.spacing.1 hc.spacing.2 hc.range.2.1.le hp
      (i := j%128) (by omega)
    have hidx : 128*((j/128:ℕ):ℤ)+((j%128:ℕ):ℤ) = j := by omega
    simpa only [hidx] using ht
  · intro j hj
    have hp := packetProofs_at hc.coefficients (k := j/128) (by omega)
    have ht := coefficientPacket_sound (by decide : (128:ℕ)≤256) hp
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

#print axioms TangentChecked.inverseMoment
end Favard.DualPower17
