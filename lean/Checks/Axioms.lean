import Favard
import Lean

open Lean Elab Command

/-! Audit every public theorem, including the finite rows and intermediate
results that may not occur in the proof term of the last reduction. -/
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if (`Favard).isPrefixOf name && info.isTheorem then
      let deps ← collectAxioms name
      for ax in deps do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unapproved axiom {ax} in {name}"
      count := count + 1
  if count == 0 then throwError "No Favard theorems found"
  logInfo m!"Checked {count} public Favard theorem declarations"

#print axioms Favard.lower_bound
#print axioms Favard.finite_folding
#print axioms Favard.energyIncrement_tent_bounds
#print axioms Favard.Cover.assigned_t
#print axioms Favard.order_of_stopping
#print axioms Favard.results_of_three_estimates

#print axioms Favard.results_of_rate_and_recovery
#print axioms Favard.integral_energy_ratio_limit
#print axioms Favard.transfer_iterate_active_le_tent
#print axioms Favard.Z_prefix_expansion
#print axioms Favard.full_results
#print axioms Favard.favard_order
#print axioms Favard.favard_limit
#print axioms Favard.favard_asymptotic
#print axioms Favard.coefficient_decimal
