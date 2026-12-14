import Favard.BalancedHistoryLayers

/-! Enlarging a high-history layer through angular bin comparability. -/
noncomputable section
open Set MeasureTheory
namespace Favard

/-- If each point of the covering set has a comparable high witness,
the covering set still costs `exp(-s*w)`, up to the fixed fifth
power of the comparability factor. -/
theorem balanced_layer_cover_markov {a b K A s w beta rho : ℝ} {j : ℕ}
    (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1) (hK : 0 ≤ K) (hrho : 1 ≤ rho)
    (hw : 0 < w) (hA : 0 < A) (hj : (j:ℝ) ≤ beta*w+1)
    (hfifth : (∫ t in Ioc a b, exteriorT j t ^ 5) ≤ K*rho^j)
    {U : Set ℝ}
    (hU : ∀ t ∈ U, ∃ t', Real.exp ((s+beta*Real.log rho)*w/5) < exteriorT j t' ∧
      exteriorT j t' ≤ A*exteriorT j t) :
    (volume.restrict (Ioc a b)).real U ≤ K*rho*A^5*Real.exp (-s*w) := by
  let σ := s-5*Real.log A/w
  have he : Real.exp ((σ+beta*Real.log rho)*w/5) =
      Real.exp ((s+beta*Real.log rho)*w/5)/A := by
    rw [show (σ+beta*Real.log rho)*w/5 =
      (s+beta*Real.log rho)*w/5-Real.log A by dsimp [σ]; field_simp [hw.ne']; ring]
    rw [Real.exp_sub,Real.exp_log hA]
  have hsub : U ⊆ {t | Real.exp ((σ+beta*Real.log rho)*w/5) < exteriorT j t} := by
    intro t ht
    obtain ⟨t',hlt,hh⟩ := hU t ht
    change Real.exp ((σ+beta*Real.log rho)*w/5) < exteriorT j t
    rw [he,div_lt_iff₀ hA,mul_comm (exteriorT j t) A]
    exact hlt.trans_le hh
  apply (measureReal_mono (μ := volume.restrict (Ioc a b)) hsub).trans
  apply (balancedHistory_fifth_markov (s:=σ) ha hab hb hK hrho hj hfifth).trans_eq
  have hp : Real.exp (5*Real.log A) = A^5 := by
    simpa only [Nat.cast_ofNat,Real.exp_log hA] using Real.exp_nat_mul (Real.log A) 5
  rw [show -σ*w = -s*w+5*Real.log A by dsimp [σ]; field_simp [hw.ne']; ring,
    Real.exp_add,hp]
  ring

end Favard
