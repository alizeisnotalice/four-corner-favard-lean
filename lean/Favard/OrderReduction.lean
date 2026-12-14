import Favard.Exterior
import Favard.Upper
import Favard.Lower

/-! Independent route to the two-sided order. The asymptotic coefficient
and the interior window estimate do not enter this argument. -/
namespace Favard

theorem order_of_shellUpper (h : shellUpper) : OrderStatement := by
  obtain ⟨c, hc, hl⟩ := lower_bound
  obtain ⟨C, hC, hu⟩ := upper_of_shellUpper h continuous_slopeLength finite_folding
  refine ⟨c, C+c, hc, by linarith, ?_⟩
  intro n hn
  have hp : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  exact ⟨hl n hn, (hu n hn).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc.le) hp.le) (Nat.cast_nonneg _))⟩

theorem order_of_near_and_fixed (ha : nearShellBound) (he : fixedExteriorBound) :
    OrderStatement :=
  order_of_shellUpper (shellUpper_of_near_and_exterior ha he)

end Favard
