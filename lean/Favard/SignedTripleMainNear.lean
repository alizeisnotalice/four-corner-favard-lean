import Favard.SignedTripleMainPulse

/-! A repeated or nearby triple is charged to the actual positive two-change
count, with a loss depending only on the maximum short-suffix multiplicity. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard.SignedTripleMain

private theorem prefix_blocks (M d : ℕ) (f : ℕ → ℝ) :
    ∑ a ∈ Finset.range (M*d), f a =
      ∑ b ∈ Finset.range d, ∑ i ∈ Finset.range M, f (i+M*b) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    simp only [Nat.add_comm (M*d)]

theorem copy_prefix_sum (n : ℕ) (t : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    copy n t F x = ∑ i ∈ Finset.range (4^n), F ((4:ℝ)^n*(x-prefixStart n i t)) := by
  induction n generalizing x with
  | zero => simp [copy,prefixStart]
  | succ n ih =>
    let M := 4^n
    have hM : 0 < M := by dsimp [M]; positivity
    have hb (b : ℕ) :
        (∑ i ∈ Finset.range M, F ((4:ℝ)^(n+1)*(x-prefixStart (n+1) (i+M*b) t))) =
          copy n t F (4*x-prefixShift b t) := by
      rw [ih]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      change F (_*(x-(prefixStart n ((i+M*b)%M) t+prefixShift ((i+M*b)/M) t)/4)) = _
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi',Nat.add_mul_div_left _ _ hM,
        Nat.div_eq_of_lt hi',zero_add,pow_succ]
      congr 1
      ring
    rw [show (4:ℕ)^(n+1) = M*4 from pow_succ _ _, prefix_blocks]
    simp_rw [hb]
    rw [copy_succ]
    norm_num [Finset.sum_range_succ, prefixShift, fourCopies]

def near (q l : ℕ) (t x : ℝ) : ℝ :=
  let J := pulse true (l+q) t x
  let D := pulse false (l+q) t x
  let jl := pulse true l t
  let dl := pulse false l t
  J*copy q t (fun u => (dl u)^2) x +
    2*D*copy q t (fun u => jl u*dl u) x -
    2*copy q t (fun u => jl u*(dl u)^2) x

def far (q l : ℕ) (t x : ℝ) :=
  pulse true (l+q) t x*(pulse false (l+q) t x)^2 - near q l t x

private theorem grouped_near_bound {ι : Type*} (A : Finset ι) (j d : ι → ℝ)
    {M : ℝ} (hM : 1 ≤ M) (hj₀ : ∀ i ∈ A, 0 ≤ j i)
    (hj₁ : ∀ i ∈ A, 0 ≤ (j i)^2-j i) (hjM : ∀ i ∈ A, j i ≤ M)
    (hd : ∀ i ∈ A, |d i| ≤ j i) :
    let J := ∑ i ∈ A, j i
    let D := ∑ i ∈ A, d i
    J*(∑ i ∈ A, (d i)^2)+2*D*(∑ i ∈ A, j i*d i)-2*(∑ i ∈ A, j i*(d i)^2) ≤
      J+3*M*(J^2-J) := by
  classical
  intro J D
  have hrest (i : ι) (hi : i ∈ A) : 0 ≤ J-j i ∧ |D-d i| ≤ J-j i := by
    have hJ : J-j i = ∑ k ∈ A.erase i, j k := by
      change (∑ k ∈ A, j k)-j i = _
      rw [← sum_erase_add _ _ hi, add_sub_cancel_right]
    have hD : D-d i = ∑ k ∈ A.erase i, d k := by
      change (∑ k ∈ A, d k)-d i = _
      rw [← sum_erase_add _ _ hi, add_sub_cancel_right]
    rw [hJ,hD]
    exact ⟨sum_nonneg fun k hk => hj₀ k (mem_of_mem_erase hk),
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => hd k (mem_of_mem_erase hk))⟩
  have step (i : ι) (hi : i ∈ A) :
      J*(d i)^2+2*D*(j i*d i)-2*(j i*(d i)^2) ≤ j i+3*M*(J*j i-j i) := by
    obtain ⟨hR,hD⟩ := hrest i hi
    have h₀ := hj₀ i hi
    have hsq : (d i)^2 ≤ (j i)^2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg h₀] using hd i hi)
    have hcap : (j i)^2 ≤ M*j i := by nlinarith only [mul_le_mul_of_nonneg_right (hjM i hi) h₀]
    have hone : (j i)^3 ≤ j i+3*M*((j i)^2-j i) := by
      calc
        _ = j i+(j i+1)*((j i)^2-j i) := by ring
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith only [hjM i hi,hM])
          (hj₁ i hi))
    have hpair : (D-d i)*(j i*d i) ≤ (J-j i)*(M*j i) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h₀]
      exact mul_le_mul hD ((mul_le_mul_of_nonneg_left (hd i hi) h₀).trans (by simpa [pow_two] using hcap))
        (by positivity) hR
    calc
      _ = j i*(d i)^2+(J-j i)*(d i)^2+2*((D-d i)*(j i*d i)) := by ring
      _ ≤ (j i)^3+(J-j i)*(M*j i)+2*((J-j i)*(M*j i)) :=
        add_le_add (add_le_add ((mul_le_mul_of_nonneg_left hsq h₀).trans_eq (by ring))
          (mul_le_mul_of_nonneg_left (hsq.trans hcap) hR))
          (mul_le_mul_of_nonneg_left hpair (by norm_num))
      _ ≤ _ := by linarith only [hone]
  calc
    _ = ∑ i ∈ A, (J*(d i)^2+2*D*(j i*d i)-2*(j i*(d i)^2)) := by
      simp only [sum_sub_distrib,sum_add_distrib,← mul_sum]
    _ ≤ ∑ i ∈ A, (j i+3*M*(J*j i-j i)) := sum_le_sum step
    _ = _ := by simp only [sum_add_distrib,sum_sub_distrib,← mul_sum, J]; ring

/-- The contribution with at least two common short-suffix groups, including
repeated words, is bounded by mass and the ordered distinct pair count. -/
theorem near_le {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) {M : ℝ} (hM : 1 ≤ M)
    (q l : ℕ) (hx : ∀ x, Z l t x ≤ M) (x : ℝ) :
    near q l t x ≤ pulse true (l+q) t x +
      3*M*((pulse true (l+q) t x)^2-pulse true (l+q) t x) := by
  let pos (i : ℕ) := (4:ℝ)^q*(x-prefixStart q i t)
  let j (i : ℕ) := pulse true l t (pos i)
  let d (i : ℕ) := pulse false l t (pos i)
  let A := Finset.range (4^q)
  have h₀ (i : ℕ) (_ : i ∈ A) : 0 ≤ j i := (pulse_nonneg_and_abs_le l t (pos i)).1
  have h₁ (i : ℕ) (_ : i ∈ A) : 0 ≤ (j i)^2-j i := by
    obtain ⟨m,hm⟩ := pulse_majorant_nat hl hu l (pos i)
    change 0 ≤ (pulse true l t (pos i))^2-pulse true l t (pos i)
    rw [hm]
    cases m <;> push_cast <;> nlinarith
  unfold near
  simp only [pulse_add _ q l t, copy_prefix_sum q t]
  exact grouped_near_bound A j d hM h₀ h₁
    (fun i _ => (pulse_majorant_le_Z hl hu l _).trans (hx _))
    (fun i _ => (pulse_nonneg_and_abs_le l t _).2)

/-- The exact decomposition used before angular integration. -/
theorem pulse_cube_eq_near_add_far (q l : ℕ) (t x : ℝ) :
    pulse true (l+q) t x * (pulse false (l+q) t x)^2 = near q l t x + far q l t x := by
  unfold far
  ring

end Favard.SignedTripleMain
