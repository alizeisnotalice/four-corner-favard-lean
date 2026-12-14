import Favard.BalancedHistoryData
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! Directed bounds for all 27 spatial moment logarithms and both fifth-moment logarithms. -/
open Finset
namespace Favard.BalancedSchedule

def expLower (x : ℚ) : ℚ := ∑ i ∈ range 30, x^i / i.factorial

theorem log_bound_of_expLower {rho x : ℚ} (hrho : 0 < rho) (hx : 0 ≤ x)
    (h : rho ≤ expLower x) : Real.log (rho:ℝ) ≤ (x:ℝ) := by
  apply (Real.log_le_iff_le_exp (by exact_mod_cast hrho)).mpr
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by exact_mod_cast hx) 30)
  unfold expLower at h
  exact_mod_cast h

def momentMillionths : Array (Array Nat) :=
  #[#[1400074,1665307,2014151,2466522,3049196,3797224,4755999,5984125,7556777],
    #[1287563,1474716,1715249,2018677,2397786,2869027,3453146,4176081,5070113],
    #[1113728,1186191,1276437,1385533,1515060,1667115,1844320,2049852,2287483]]

set_option maxHeartbeats 0 in
private theorem logWitnesses : ∀ (h : Fin 3) (k : Fin 9),
    0 < ((momentMillionths[h.val]!)[k.val]! : ℚ)/1000000 ∧
    ((momentMillionths[h.val]!)[k.val]! : ℚ)/1000000 ≤
      expLower (((momentLogs[h.val]!)[k.val]! : ℚ)/Q) := by decide +kernel

theorem moment_log_bounds (h : Fin 3) (k : Fin 9) :
    Real.log (((momentMillionths[h.val]!)[k.val]! : ℝ)/1000000) ≤
      ((momentLogs[h.val]!)[k.val]! : ℝ)/Q := by
  obtain ⟨hr,hc⟩ := logWitnesses h k
  simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using log_bound_of_expLower hr (show (0:ℚ) ≤ ((momentLogs[h.val]!)[k.val]! : ℚ)/Q by positivity) hc

theorem zone_one_log_bound : Real.log ((366947:ℝ)/100000) ≤ (zone1.logRho:ℝ)/Q := by
  simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using log_bound_of_expLower (rho:=(366947:ℚ)/100000)
    (x:=(zone1.logRho:ℚ)/Q) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem zone_two_log_bound : Real.log ((265930:ℝ)/100000) ≤ (zone2.logRho:ℝ)/Q := by
  simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using log_bound_of_expLower (rho:=(265930:ℚ)/100000)
    (x:=(zone2.logRho:ℚ)/Q) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Favard.BalancedSchedule
