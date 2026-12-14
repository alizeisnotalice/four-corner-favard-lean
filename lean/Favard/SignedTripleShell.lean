import Favard.SignedTripleAngleScale

/-! Explicit shell enlargement and the uniform near-tiling count used
when spreading the active prefix angles. -/
noncomputable section
open Set
namespace Favard.TripleGeometry

def signedShellSpreadInterval (a : ℝ) : Set ℝ := Icc (1/3:ℝ) (1/3+(21/10)*a)

def signedShellSupportInterval (a : ℝ) : Set ℝ := Icc (1/3+a/10) (1/3+2*a)

def signedShellBlockLength (ε : ℝ) : ℕ := max 1 ⌈1/(2*ε)⌉₊

theorem signedShellBlockLength_pos (ε : ℝ) : 0 < signedShellBlockLength ε :=
  Nat.zero_lt_one.trans_le (le_max_left _ _)

theorem signedShellBlockLength_mul {ε : ℝ} (hε : 0 < ε) :
    1 ≤ 2*ε*(signedShellBlockLength ε:ℝ) := by
  have hc := Nat.le_ceil (1/(2*ε))
  have hL : (⌈1/(2*ε)⌉₊ : ℝ) ≤ (signedShellBlockLength ε:ℝ) := by
    exact_mod_cast (le_max_right (1:ℕ) ⌈1/(2*ε)⌉₊)
  exact ((div_le_iff₀ (by positivity : (0:ℝ) < 2*ε)).1 (hc.trans hL)).trans_eq (mul_comm _ _)

theorem signedShellSpreadInterval_band {a : ℝ} (ha : a ≤ 1/20) :
    signedShellSpreadInterval a ⊆ Icc (1/3:ℝ) (1/2) := by
  intro z hz
  have hz' : z ≤ 1/3+(21/10)*a := hz.2
  exact ⟨hz.1,by linarith only [ha,hz']⟩

theorem signedShellSpreadInterval_window {a d z : ℝ} (hd : d ≤ a/30)
    (hz : z ∈ signedShellSupportInterval a) :
    Icc (z-3*d) (z+3*d) ⊆ signedShellSpreadInterval a := by
  intro u hu
  exact ⟨by linarith only [hd,hz.1,hu.1],by linarith only [hd,hz.2,hu.2]⟩

theorem signedShellSpreadInterval_multiplicity (m L : ℕ) (hL : 0 < L) {a ε : ℝ}
    (ha₀ : 0 ≤ a) (ha : a ≤ 1/20) (hε : 0 ≤ ε) (hLε : 1 ≤ 2*ε*(L:ℝ))
    (hsmall : 7*a*(4:ℝ)^L < 1) {z : ℝ} (hz : z ∈ signedShellSpreadInterval a) (x : ℝ) :
    Z m (z/(1-z)) x ≤ 2*(4:ℝ)^(ε*(m:ℝ)) := by
  have hzBand := signedShellSpreadInterval_band ha hz
  have hp : 0 < 1-z := by linarith only [hzBand.2]
  have hl : 1/2 ≤ z/(1-z) := (le_div_iff₀ hp).2 (by linarith only [hzBand.1])
  have hu : z/(1-z) ≤ 1 := (div_le_iff₀ hp).2 (by linarith only [hzBand.2])
  have ht : 2*tilt (z/(1-z)) ≤ 7*a := by
    rw [tilt_to_chartPulseParameter (by linarith only [hp])]
    unfold chartPulseParameter
    have hz' : z ≤ 1/3+(21/10)*a := hz.2
    linarith only [hz',ha₀]
  exact Z_smallAngle_rpow m L hL hl hu
    ((mul_le_mul_of_nonneg_right ht (by positivity)).trans_lt hsmall) hε hLε x

theorem signedShellSpreadInterval_envelope (m : ℕ) {a ε : ℝ}
    (ha₀ : 0 ≤ a) (ha : a ≤ 1/20) (hε : 0 < ε)
    (hsmall : a ≤ 1/(14*(4:ℝ)^signedShellBlockLength ε))
    {z : ℝ} (hz : z ∈ signedShellSpreadInterval a) (x : ℝ) :
    Z m (z/(1-z)) x ≤ 2*(4:ℝ)^(ε*(m:ℝ)) := by
  let L := signedShellBlockLength ε
  apply signedShellSpreadInterval_multiplicity m L (signedShellBlockLength_pos ε)
    ha₀ ha hε.le (signedShellBlockLength_mul hε) _ hz x
  have h4 : 0 < (4:ℝ)^L := by positivity
  calc
    _ ≤ 7*(1/(14*(4:ℝ)^L))*(4:ℝ)^L := by gcongr
    _ = 1/2 := by field_simp [h4.ne'] <;> norm_num
    _ < 1 := by norm_num

/-- The explicit angular interval meets all input conditions for the
long-pattern occupancy and spreading bound. -/
theorem signedShellSpreadInputs (m : ℕ) {a ε : ℝ} {J : Set ℝ}
    (ha₀ : 0 ≤ a) (ha : a ≤ 1/20) (hε : 0 < ε)
    (hsmall : a ≤ 1/(14*(4:ℝ)^signedShellBlockLength ε))
    (hmeshd : kernelScale m ≤ a/30) (hJ : J ⊆ signedShellSupportInterval a) :
    let I := signedShellSpreadInterval a
    MeasurableSet I ∧ I ⊆ Icc (1/3:ℝ) (1/2) ∧
    (∀ z ∈ J, Icc (z-3*kernelScale m) (z+3*kernelScale m) ⊆ I) ∧
    (∀ z ∈ I, ∀ x, Z m (z/(1-z)) x ≤ 2*(4:ℝ)^(ε*(m:ℝ))) :=
  ⟨measurableSet_Icc,signedShellSpreadInterval_band ha,
    fun _ hz => signedShellSpreadInterval_window hmeshd (hJ hz),
    fun _ hz x => signedShellSpreadInterval_envelope m ha₀ ha hε hsmall hz x⟩

end Favard.TripleGeometry
