import Favard.BalancedEndpointInverseData

namespace Favard.BalancedEndpointInverse

theorem checkRange_join {t : ℕ → Bool} {l a b : ℕ}
    (h₁ : checkRange t l a = true) (h₂ : checkRange t (l+a) b = true) :
    checkRange t l (a+b) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  have hk' := List.mem_range.mp hk
  by_cases ha : k < a
  · exact checkRange_at h₁ (k:=l+k) (by omega) (by omega)
  · exact checkRange_at h₂ (k:=l+k) (by omega) (by omega)

end Favard.BalancedEndpointInverse
