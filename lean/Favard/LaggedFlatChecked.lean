import Favard.LaggedFlatData

/-! Kernel checks of the two original delayed flat splines. -/
namespace Favard.LaggedSpatial
open Favard.LaggedInverse
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem flatLower_checked : ∀ k : ℕ, k ≤ 1280 →
    flatCheck (200000000) (1189129686) flatMinusData k = true := by
  intro k hk
  have hh : checkedUniformBlocks (flatCheck (200000000) (1189129686) flatMinusData) 32 41 := by
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    trivial
  exact checkedUniformBlocks_at hh (by omega)

theorem flatUpper_checked : ∀ k : ℕ, k ≤ 1280 →
    flatCheck (-200000000) (-1210969686) flatPlusData k = true := by
  intro k hk
  have hh : checkedUniformBlocks (flatCheck (-200000000) (-1210969686) flatPlusData) 32 41 := by
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    refine ⟨?_, by decide +kernel⟩
    trivial
  exact checkedUniformBlocks_at hh (by omega)

end Favard.LaggedSpatial
