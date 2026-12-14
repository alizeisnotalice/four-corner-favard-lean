import Favard.BalancedInverse122864DataCompat
import Favard.BalancedEndpointInversePacked

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem checkRange_append {t : ℕ → Bool} {l m n : ℕ}
    (h₁ : checkRange t l m = true) (h₂ : checkRange t (l+m) n = true) :
    checkRange t l (m+n) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  have hₖ := List.mem_range.mp hk
  by_cases h : k < m
  · exact checkRange_at h₁ (by omega) (by omega)
  · exact checkRange_at h₂ (by omega) (by omega)
private theorem cell122864_cell08_part0 :
    checkRange (fun k => cellVecChunked cell122864 256 (256*(k:ℤ)) 265930 100000) 256 8 = true := by
  decide +kernel
private theorem cell122864_cell08_part1 :
    checkRange (fun k => cellVecChunked cell122864 256 (256*(k:ℤ)) 265930 100000) 264 8 = true := by
  decide +kernel
private theorem cell122864_cell08_part2 :
    checkRange (fun k => cellVecChunked cell122864 256 (256*(k:ℤ)) 265930 100000) 272 8 = true := by
  decide +kernel
private theorem cell122864_cell08_part3 :
    checkRange (fun k => cellVecChunked cell122864 256 (256*(k:ℤ)) 265930 100000) 280 8 = true := by
  decide +kernel
theorem cell122864_cell08 :
    checkRange (fun k => cellVecChunked cell122864 256 (256*(k:ℤ)) 265930 100000) 256 32 = true := by
  exact checkRange_append (t := (fun k => cellVecChunked cell122864 256 (256*(k:ℤ)) 265930 100000)) (l := 256) (m := 8) (n := 24) cell122864_cell08_part0
    (checkRange_append (t := (fun k => cellVecChunked cell122864 256 (256*(k:ℤ)) 265930 100000)) (l := 264) (m := 8) (n := 16) cell122864_cell08_part1
      (checkRange_append (t := (fun k => cellVecChunked cell122864 256 (256*(k:ℤ)) 265930 100000)) (l := 272) (m := 8) (n := 8) cell122864_cell08_part2 cell122864_cell08_part3))
#print axioms cell122864_cell08
end Favard.BalancedEndpointInverse
