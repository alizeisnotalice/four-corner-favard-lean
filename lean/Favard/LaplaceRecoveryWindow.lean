import Favard.LaplaceRecovery

/-! A terminal-depth Laplace law implies the comparable-depth formulation
on the same shells, using the terminal law at a smaller power-window exponent. -/

noncomputable section
open MeasureTheory Filter
namespace Favard

/-- The shell Laplace law (7) at terminal depth. -/
def terminalShellLaplaceLaw : Prop :=
  ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε →
    ∀ γ : ℝ, 0 < γ → γ < 1/2 →
      ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
        let a := radius (k+1)
        (n : ℝ)^(-1+γ) ≤ a → a ≤ (n : ℝ)^(-γ) →
          (∫ t in (1/2+a)..(1/2+2*a),
            |normalizedShellLaplace n A t - A/(1+A)|) ≤ ε*a

theorem shellLaplaceLaw_of_terminalShellLaplaceLaw (h : terminalShellLaplaceLaw) :
    shellLaplaceLaw := by
  intro A hA ε hε γ hγ hγ' δ hδ _
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (h A hA ε hε (γ/2) (by positivity) (by linarith))
  have hnlarge := tendsto_natCast_atTop_atTop (R := ℝ)
  have hpow := (tendsto_rpow_atTop (show 0 < γ/2 by positivity)).comp hnlarge
  filter_upwards [eventually_ge_atTop 1, hnlarge.eventually_ge_atTop ((N:ℝ)/δ),
    hpow.eventually_ge_atTop (δ^(-1+γ/2))] with n hn hnN hnP
  intro k a hal hau m hm hmn
  change δ^(-1+γ/2) ≤ (n : ℝ)^(γ/2) at hnP
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hm₀ : 0 < (m : ℝ) := (mul_pos hδ hn₀).trans_le hm
  have hNm : N ≤ m := by
    have h' : (N : ℝ) ≤ m := ((div_le_iff₀ hδ).mp hnN).trans (by simpa [mul_comm] using hm)
    exact_mod_cast h'
  have hlo : (m : ℝ)^(-1+γ/2) ≤ (n : ℝ)^(-1+γ) := by
    calc
      _ ≤ (δ*(n : ℝ))^(-1+γ/2) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hδ hn₀) hm (by linarith)
      _ = δ^(-1+γ/2)*(n : ℝ)^(-1+γ/2) := Real.mul_rpow hδ.le hn₀.le
      _ ≤ (n : ℝ)^(γ/2)*(n : ℝ)^(-1+γ/2) :=
        mul_le_mul_of_nonneg_right hnP (Real.rpow_nonneg hn₀.le _)
      _ = _ := by rw [← Real.rpow_add hn₀]; congr 1; ring
  have hup : (n : ℝ)^(-γ) ≤ (m : ℝ)^(-(γ/2)) := by
    exact (Real.rpow_le_rpow_of_exponent_le hn₁ (show -γ ≤ -(γ/2) by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos hm₀ hmn' (by linarith))
  exact hN m hNm k (hlo.trans hal) (hau.trans hup)

end Favard
