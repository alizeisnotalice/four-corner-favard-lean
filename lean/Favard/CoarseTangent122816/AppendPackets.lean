import Favard.DualPower17BlockAssembly
namespace Favard.CoarseTangent122816
open DualRows DualPower17 PackedLanes Set MeasureTheory
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem appendPackets {p : ℕ → Prop} {m n : ℕ} (hm : PacketProofs p m)
    (hn : PacketProofs (fun k => p (m+k)) n) : PacketProofs p (m+n) := by
  induction n with
  | zero => exact hm
  | succ n ih => exact ⟨ih hn.1, hn.2⟩
end Favard.CoarseTangent122816
