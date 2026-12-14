import Favard.BalancedEndpointPointwise
import Favard.BalancedHistoryMoment

/-! Restart the original endpoint history using separate lower and upper factors. -/
noncomputable section
open Set MeasureTheory
namespace Favard.BalancedSchedule

theorem endpointLayerRunInput_of_pointwise
    {a b rho H L A C W₀ : ℝ} {d : ℕ} {ls : List Layer} (costs : Fin ls.length → LowerCosts)
    (ha : 1/2 < a) (hb : b ≤ 1) (hL : 0 < L) (hA : 0 < A) (hC : 0 ≤ C)
    (hvalid : ∀ i, (costs i).Valid 192)
    (hend : ∀ i, (costs i).long 192 = (lastLong ls[i]:ℝ)/1000000000)
    (hgeom : ∀ (n : ℕ) (w : ℝ), W₀ ≤ w → ∃ bad : Fin ls.length → Set ℝ,
      (∀ i, (volume.restrict (Ioc a b)).real (bad i) ≤ H*((n:ℝ)+1)^d*Real.exp (-w)) ∧
      ∀ (i : Fin ls.length) (t : ℝ), t ∈ Ioc a b → t ∉ bad i →
      (ls[i].left=0 ∨ threshold rho w ls[i].left < exteriorT (prefixIndex n w) t) →
      exteriorT (prefixIndex n w) t ≤ threshold rho w ls[i].right →
      EndpointPointwise (costs i) 192 n w t L A C) :
    ∃ W : ℝ, layerRunInput a b rho ls d H W := by
  choose Wi hWi hrun using fun i => endpointLongStages (hvalid i) hL hA hC (i:=192) le_rfl
  let W := max (max 1 W₀) (∑ i, Wi i)
  refine ⟨W,?_⟩
  intro n w hw
  have hWW : max 1 W₀ ≤ w := (le_max_left _ _).trans hw
  have hw₀ : 0 ≤ w := zero_le_one.trans ((le_max_left _ _).trans hWW)
  obtain ⟨bad,hbad,hgood⟩ := hgeom n w ((le_max_right _ _).trans hWW)
  refine ⟨bad,hbad,?_⟩
  intro i t ht hbad' hlo hhi k hk
  have htl := ha.trans ht.1
  have htu := ht.2.trans hb
  obtain ⟨hjk,hkn⟩ := Finset.mem_Icc.mp hk
  let j := prefixIndex n w
  change j ≤ k at hjk
  by_cases hj : j = n
  · have hkn' : k = n := le_antisymm hkn (hj ▸ hjk)
    subst k
    rw [Nat.sub_self]
    have hr : historyR (List.replicate n 192) 192 0 t = 1 := by
      simp only [historyR,List.replicate_zero,List.append_nil]
      exact div_self (historyD_pos _ htl htu).ne'
    rw [hr]
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hw₀
  · have hceil : ⌈(1033/1000:ℝ)*w⌉₊ ≤ n := by
      by_contra! h
      exact hj (min_eq_left h.le)
    have hj' : j = ⌈(1033/1000:ℝ)*w⌉₊ := min_eq_right hceil
    have hβ : (1033/1000:ℝ)*w ≤ k :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (hj' ▸ hjk))
    have hw' : Wi i ≤ w := (Finset.single_le_sum (f:=Wi)
      (fun l _ => zero_le_one.trans (hWi l)) (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans hw)
    have h := hrun i w hw' (P:=List.replicate k 192) (b:=n-k) htl htu
      (hgood i t ht hbad' hlo hhi) ⟨k,rfl⟩
      (by simpa using hβ) (by simpa [Nat.add_sub_of_le hkn])
    rw [hend i] at h
    exact h

end Favard.BalancedSchedule
