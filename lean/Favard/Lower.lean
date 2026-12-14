import Favard.AveragedEnergy
import Favard.ShellLower
import Favard.LowerFinal

namespace Favard

theorem shell_lower (n k : ℕ) (hk : k < Nat.log 2 n) :
    (1/1600 : ℝ) ≤ shell n k :=
  shell_lower_of_energy energy_intervalIntegrable shell_energy_bound n k hk

theorem lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → c * Real.log n / n ≤ favardLength n :=
  lower_of_shells shell_lower

end Favard
