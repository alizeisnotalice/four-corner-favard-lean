import Favard.DualRowsPacked

/-! Assemble independently verified contiguous ranges of finite comparisons.
This lets large rows provide proof declarations in several smaller modules. -/
namespace Favard.DualRows

/-- Assertions indexed by `start`, …, `start+count-1`. -/
def indexShard (test : ℕ → Prop) (start : ℕ) : ℕ → Prop
  | 0 => True
  | count+1 => indexShard test start count ∧ test (start+count)

abbrev packetShard (test : ℕ → ℕ → Bool) (total start count : ℕ) : Prop :=
  indexShard (fun i => test (min 256 (total-256*i)) (256*i) = true) start count

abbrev blockShard (test : ℕ → Bool) (start count : ℕ) : Prop :=
  indexShard (fun i => checkRange test (32*i) 32 = true) start count

theorem joinPacketShard {test : ℕ → ℕ → Bool} {total start count : ℕ}
    (earlier : checkedPackets test total start) (shard : packetShard test total start count) :
    checkedPackets test total (start+count) := by
  induction count with
  | zero => simpa using earlier
  | succ count ih => exact ⟨ih shard.1, shard.2⟩

theorem joinBlockShard {test : ℕ → Bool} {start count : ℕ}
    (earlier : checkedBlocks test start) (shard : blockShard test start count) :
    checkedBlocks test (start+count) := by
  induction count with
  | zero => simpa using earlier
  | succ count ih => exact ⟨ih shard.1, shard.2⟩

end Favard.DualRows
