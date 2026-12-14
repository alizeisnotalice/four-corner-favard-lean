import Favard.CopyEnergy

/-! A small-angle multiplicity bound from the perturbed tiling and the
short-window mass estimate used by the independent prefix strips. -/
noncomputable section
open Set MeasureTheory
namespace Favard

/-- A tiling perturbation smaller than half the spacing retains at most
two active starts, including exceptional angles and endpoint ties. -/
theorem Z_two_of_tilt_small (k : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1)
    (hp : 2*tilt t*(4:ℝ)^k < 1) (x : ℝ) : Z k t x ≤ 2 := by
  classical
  let p := tilt t
  let M := (4:ℝ)^k
  have hp₀ : 0 ≤ p := by unfold p tilt; apply div_nonneg <;> linarith
  have hM : 0 < M := by dsimp [M]; positivity
  let W := (Finset.range (4^k)).filter fun i =>
    x ∈ Icc (tileStart (4^k) i (prefixCoeff k i) t)
      (tileStart (4^k) i (prefixCoeff k i) t + 1/((4^k:ℕ):ℝ))
  let U : ℤ := ⌊M*(x+p)⌋
  let e : ℕ ↪ ℤ := ⟨Int.ofNat,Int.ofNat_injective⟩
  have hcard : W.card ≤ 2 := by
    have hsub : W.map e ⊆ {U,U-1} := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.1 hi
      obtain ⟨hj₁,hj₂⟩ := Finset.mem_filter.1 hj
      have hcoeff := abs_le.mp ((hasTiles_prefixCoeff k).1 j (Finset.mem_range.1 hj₁))
      have hu : x ≤ (j:ℝ)/M+prefixCoeff k j*p+1/M := by
        simpa [tileStart,p,M] using hj₂.2
      have hl : (j:ℝ)/M+prefixCoeff k j*p ≤ x := by
        simpa [tileStart,p,M] using hj₂.1
      have hjU : (j:ℤ) ≤ U := by
        apply Int.le_floor.2
        push_cast
        have h := mul_le_mul_of_nonneg_right hcoeff.1 hp₀
        have hh : (j:ℝ)/M ≤ x+p := by linarith only [h,hl]
        simpa only [mul_comm] using (div_le_iff₀ hM).1 hh
      have hjL : U-2 < (j:ℤ) := by
        suffices H : (U:ℝ)-2 < (j:ℝ) by exact_mod_cast H
        have h := mul_le_mul_of_nonneg_right hcoeff.2 hp₀
        have hh : x-p-1/M ≤ (j:ℝ)/M := by linarith only [h,hu]
        have hh' := mul_le_mul_of_nonneg_left hh hM.le
        have hcancel : M*((j:ℝ)/M) = j := (mul_comm _ _).trans (div_mul_cancel₀ _ hM.ne')
        have hcancel' : M*(1/M) = 1 := (mul_comm _ _).trans (div_mul_cancel₀ _ hM.ne')
        rw [hcancel,mul_sub,mul_sub,hcancel'] at hh'
        have hfloor : (U:ℝ) ≤ M*(x+p) := Int.floor_le _
        change 2*p*M < 1 at hp
        nlinarith only [hh',hfloor,hp]
      have hjCases : (j:ℤ) = U ∨ (j:ℤ) = U-1 := by omega
      simpa [e] using hjCases
    exact (Finset.card_map (s := W) e).ge.trans ((Finset.card_le_card hsub).trans Finset.card_le_two)
  have he : Z k t x = W.card := by
    rw [(hasTiles_prefixCoeff k).2.2 t hl hu]
    simp only [tile,indicator,W,Finset.natCast_card_filter]
  rw [he]
  exact_mod_cast hcard

theorem Z_depth_factor (j l : ℕ) (t : ℝ) (ht : 0 ≤ t) {M : ℝ}
    (h : ∀ x, Z l t x ≤ M) (x : ℝ) : Z (l+j) t x ≤ M*Z j t x := by
  induction j generalizing x with
  | zero =>
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · simpa [Z,hx] using h x
    · have hb : Z l t x = 0 :=
        le_antisymm (le_of_not_gt fun hp => hx (Z_pos_subset l ht hp)) (Z_nonneg _ _ _)
      simp [hb,Z,hx]
  | succ j ih =>
    rw [Nat.add_succ,Z_succ,Z_succ]
    linarith only [ih (4*x),ih (4*x-normShift t),ih (4*x-(3-normShift t)),ih (4*x-3)]

/-- A bound of two at one depth multiplies over consecutive blocks of
digits. The remaining digits are again covered by the same tiling bound. -/
theorem Z_smallAngle_blocks (k L : ℕ) (hL : 0 < L) {t : ℝ}
    (hl : 1/2 ≤ t) (hu : t ≤ 1) (hp : 2*tilt t*(4:ℝ)^L < 1) (x : ℝ) :
    Z k t x ≤ (2:ℝ)^(k/L+1) := by
  let r := k%L
  have hr : r < L := Nat.mod_lt _ hL
  have hp₀ : 0 ≤ 2*tilt t := by
    have h : 0 ≤ tilt t := by unfold tilt; apply div_nonneg <;> linarith
    positivity
  have hp' : 2*tilt t*(4:ℝ)^r < 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hr.le) hp₀).trans_lt hp
  have h (j : ℕ) (y : ℝ) : Z (r+j*L) t y ≤ (2:ℝ)^(j+1) := by
    induction j with
    | zero => simpa using Z_two_of_tilt_small r hl hu hp' y
    | succ j ih =>
      rw [Nat.succ_mul,← Nat.add_assoc, Nat.add_comm (r+j*L),pow_succ]
      exact (Z_depth_factor _ _ t (by linarith : 0 ≤ t) (Z_two_of_tilt_small L hl hu hp) y).trans
        ((mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 2)).trans_eq (mul_comm _ _))
  have hk : k = r+(k/L)*L := by dsimp [r]; rw [mul_comm, Nat.mod_add_div]
  exact (congrArg (fun a => Z a t x) hk).le.trans (h (k/L) x)

end Favard
