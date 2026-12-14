import Favard.BlockLaplace

noncomputable section
open MeasureTheory Set Finset Filter Topology
namespace Favard

/-- Characteristic parameter at depth j on the backward trajectory ending at A/(np). -/
def blockParameter (n j : ℕ) (A p : ℝ) : ℝ :=
  A / (p*((n : ℝ)+A*((n : ℝ)-(j : ℝ))))

/-- Absolute remainder of (6) for one step, with the parameter at its right end. -/
def blockTaylorError (u v : ℕ) (t q : ℝ) : ℝ :=
  |blockG v t q - blockG u t q + ((v : ℝ)-u)*tilt t*q^2*blockGFirst u t q|

theorem blockParameter_pos {n j : ℕ} {A p : ℝ} (hn : 0 < n)
    (hj : j ≤ n) (hA : 0 < A) (hp : 0 < p) : 0 < blockParameter n j A p := by
  have h : (0:ℝ) ≤ (n:ℝ)-(j:ℝ) := sub_nonneg.mpr (by exact_mod_cast hj)
  unfold blockParameter
  positivity

theorem blockParameter_le {n j : ℕ} {A p : ℝ} (hn : 0 < n)
    (hj : j ≤ n) (hA : 0 < A) (hp : 0 < p) : blockParameter n j A p ≤ A/((n:ℝ)*p) := by
  have h : (0:ℝ) ≤ (n:ℝ)-(j:ℝ) := sub_nonneg.mpr (by exact_mod_cast hj)
  apply div_le_div_of_nonneg_left hA.le (by positivity)
  nlinarith only [mul_nonneg (mul_nonneg hp.le hA.le) h]

private theorem blockParameter_step {n i j : ℕ} {A p : ℝ} (hn : 0 < n)
    (hij : i ≤ j) (hj : j ≤ n) (hA : 0 < A) (hp : 0 < p) :
    blockParameter n i A p =
      blockParameter n j A p / (1+(((j:ℝ)-(i:ℝ))*p)*blockParameter n j A p) := by
  have hj' : (0:ℝ) ≤ (n:ℝ)-(j:ℝ) := sub_nonneg.mpr (by exact_mod_cast hj)
  have hi' : (0:ℝ) ≤ (n:ℝ)-(i:ℝ) := sub_nonneg.mpr (by exact_mod_cast hij.trans hj)
  have h₁ : 0 < (n:ℝ)+A*((n:ℝ)-(i:ℝ)) := by positivity
  have h₂ : 0 < (n:ℝ)+A*((n:ℝ)-(j:ℝ)) := by positivity
  have h₃ : 0 ≤ ((j:ℝ)-(i:ℝ))*p := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hij)) hp.le
  have h₄ := blockParameter_pos hn hj hA hp
  have h₅ : 0 < 1+(((j:ℝ)-(i:ℝ))*p)*blockParameter n j A p := by positivity
  apply (eq_div_iff h₅.ne').mpr
  unfold blockParameter
  field_simp
  ring

private theorem blockG_zero (t s : ℝ) : blockG 0 t s = 1 - Real.exp (-s) := by
  have hfun : (fun x => 1 - Real.exp (-s*Z 0 t x)) =
      (fun x => (1-Real.exp (-s))*Z 0 t x) := by
    funext x
    unfold Z
    by_cases hx : x ∈ Icc (0:ℝ) 1 <;> simp [hx]
  rw [blockG,hfun,integral_const_mul,integral_Z,mul_one]

private theorem blockG_zero_error {t s : ℝ} (hs : 0 < s) :
    |blockG 0 t s - s| ≤ s^2 := by
  rw [blockG_zero,abs_of_nonpos (by linarith [Real.add_one_le_exp (-s)])]
  have h₁ : 0 < 1+s := by positivity
  have h₂ : Real.exp (-s) ≤ 1/(1+s) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le h₁ (by linarith [Real.add_one_le_exp s])
  have h₃ : 1/(1+s) ≤ 1-s+s^2 := by
    apply (div_le_iff₀ h₁).mpr
    nlinarith [show 0 ≤ s^3 by positivity]
  linarith

private theorem block_triangle (x y z c e : ℝ) (he : |y-z-c| ≤ e) :
    |x-z| ≤ |x-y+c|+e := by
  calc
    _ = |(x-y+c)+(y-z-c)| := by congr 1; ring
    _ ≤ |x-y+c|+|y-z-c| := abs_add_le _ _
    _ ≤ _ := add_le_add (le_refl _) he

set_option maxHeartbeats 400000 in
/-- Finite, slopewise version of (6) implies (7), on any monotone partition,
including a shorter last block. The mesh term here retains the exact sum of
squared relative block lengths. -/
theorem normalizedShellLaplace_telescope {n N : ℕ} (d : ℕ → ℕ) (hd : Monotone d)
    (h₀ : d 0 = 0) (hN : d N = n) (hn : 0 < n) {A t : ℝ} (hA : 0 < A)
    (hp : 0 < tilt t) :
    |normalizedShellLaplace n A t - A/(1+A)| ≤
      ((n:ℝ)*tilt t)*(∑ i ∈ range N, blockTaylorError (d i) (d (i+1)) t
        (blockParameter n (d (i+1)) A (tilt t))) +
      A^3*(∑ i ∈ range N, (((d (i+1):ℝ)-(d i:ℝ))/(n:ℝ))^2) +
      A^2/((n:ℝ)*tilt t) := by
  let p := tilt t
  have hp0 : p ≠ 0 := hp.ne'
  let M := (n:ℝ)*p
  have hM : 0 < M := mul_pos (by exact_mod_cast hn) hp
  let q := fun i => blockParameter n (d i) A p
  let F := fun i => M*blockG (d i) t (q i)
  let E := fun i => blockTaylorError (d i) (d (i+1)) t (q (i+1))
  let w := fun i => (d (i+1):ℝ)-(d i:ℝ)
  have hw i : 0 ≤ w i := sub_nonneg.mpr (by exact_mod_cast hd (Nat.le_succ i))
  have hstep i (hi : i < N) : |F (i+1)-F i| ≤ M*E i + A^3*(w i/(n:ℝ))^2 := by
    have hdn : d (i+1) ≤ n := hN ▸ hd (Nat.succ_le_of_lt hi)
    have hq := blockParameter_pos hn hdn hA hp
    have hbp := mul_nonneg (hw i) hp.le
    have h := blockLaplace_parameter_shift (d i) t hq hbp
    have hqi := blockParameter_step hn (hd (Nat.le_succ i)) hdn hA hp
    change q i = q (i+1)/(1+(w i*p)*q (i+1)) at hqi
    change |blockG (d i) t (q (i+1)) - blockG (d i) t (q (i+1)/(1+(w i*p)*q (i+1))) -
      (w i*p)*(q (i+1))^2*blockGFirst (d i) t (q (i+1))| ≤ _ at h
    rw [← hqi] at h
    have hiE' : |blockG (d (i+1)) t (q (i+1))-blockG (d i) t (q i)| ≤
        E i + (w i*p)^2*(q (i+1))^3 :=
      block_triangle (blockG (d (i+1)) t (q (i+1))) (blockG (d i) t (q (i+1)))
        (blockG (d i) t (q i)) ((w i*p)*(q (i+1))^2*blockGFirst (d i) t (q (i+1)))
        ((w i*p)^2*(q (i+1))^3) h
    change |M*_ - M*_| ≤ _
    rw [← mul_sub,abs_mul,abs_of_pos hM]
    calc
      _ ≤ M*(E i+(w i*p)^2*(q (i+1))^3) := mul_le_mul_of_nonneg_left hiE' hM.le
      _ ≤ M*(E i+(w i*p)^2*(A/M)^3) := by
        apply mul_le_mul_of_nonneg_left _ hM.le
        apply add_le_add (le_refl _)
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact pow_le_pow_left₀ hq.le (blockParameter_le hn hdn hA hp) 3
      _ = _ := by dsimp [M]; field_simp [hp0]
  have htel : |F N-F 0| ≤ M*(∑ i ∈ range N, E i) +
      A^3*(∑ i ∈ range N, (w i/(n:ℝ))^2) := by
    rw [← sum_range_sub F N]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i hi => hstep i (mem_range.mp hi))).trans_eq
      (by rw [sum_add_distrib,mul_sum,mul_sum]))
  have hqN : q N = A/M := by simp [q,blockParameter,hN,M,mul_comm]
  have hq₀ : q 0 = A/(1+A)/M := by
    dsimp [q,blockParameter,M]
    rw [h₀]
    simp only [Nat.cast_zero,sub_zero]
    rw [show (n:ℝ)+A*(n:ℝ) = (1+A)*(n:ℝ) by ring]
    field_simp [hp0,show (1+A) ≠ 0 by positivity]
  have hq₀pos : 0 < q 0 := hq₀ ▸ div_pos (div_pos hA (by positivity)) hM
  have hfit : M*q 0 = A/(1+A) := by rw [hq₀]; field_simp
  have hinit : |F 0 - A/(1+A)| ≤ A^2/M := by
    change |M*blockG (d 0) t (q 0)-_| ≤ _
    rw [← hfit,h₀,← mul_sub,abs_mul,abs_of_pos hM]
    calc
      _ ≤ M*(q 0)^2 := mul_le_mul_of_nonneg_left (blockG_zero_error hq₀pos) hM.le
      _ ≤ M*(A/M)^2 := by
        gcongr
        exact blockParameter_le hn (show d 0 ≤ n by rw [h₀]; omega) hA hp
      _ = _ := by field_simp
  have hf : normalizedShellLaplace n A t = F N := by
    rw [normalizedShellLaplace_eq_integral]
    dsimp only [F]
    rw [hN,hqN]
    rfl
  rw [hf]
  calc
    _ = |(F N-F 0)+(F 0-A/(1+A))| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add htel hinit)

end Favard
