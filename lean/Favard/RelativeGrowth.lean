import Favard.ReciprocalIntegral

/-! Summability of positive reciprocal costs on continuous rows with uniform
growth 7/8 and the equal-block relative square estimate. -/

noncomputable section
open MeasureTheory Set Filter Finset
namespace Favard

private abbrev growthBase : ℝ := 8/7
private abbrev costBase : ℝ := 99/100

private theorem equal_split_decay (k : ℕ) :
    growthBase^k * (growthBase^(k/2+1))^2 * (9/16:ℝ)^(k/2) ≤ 2 * (costBase^k)^2 := by
  let b := k/2
  change growthBase^k * (growthBase^(b+1))^2 * (9/16:ℝ)^b ≤ _
  have hr : ((growthBase^4)*(9/16:ℝ))^b ≤ (costBase^4)^b :=
    pow_le_pow_left₀ (by norm_num [growthBase]) (by norm_num [growthBase,costBase]) _
  have hnon : 0 ≤ (costBase^4)^b := by positivity
  have hp (x : ℝ) : x^(2*b) = (x^b)^2 := by rw [Nat.mul_comm, pow_mul]
  have hq (x : ℝ) : (x^4)^b = (x^b)^4 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
  have he : growthBase^(2*b) * (growthBase^(b+1))^2 * (9/16:ℝ)^b =
      growthBase^2 * ((growthBase^4)*(9/16:ℝ))^b := by
    rw [hp, pow_succ, mul_pow (growthBase^4), hq]
    ring
  have hq' : (costBase^(2*b))^2 = (costBase^4)^b := by rw [hp, hq]; ring
  rcases (show k = 2*b ∨ k = 2*b+1 by dsimp [b]; omega) with hk | hk
  · rw [hk, he, hq']
    exact mul_le_mul (by norm_num) hr (by positivity) (by norm_num)
  · rw [hk, pow_succ growthBase (2*b), pow_succ costBase (2*b)]
    rw [show growthBase^(2*b)*growthBase*(growthBase^(b+1))^2*(9/16:ℝ)^b =
      growthBase * (growthBase^(2*b)*(growthBase^(b+1))^2*(9/16:ℝ)^b) by ring, he,
      mul_pow (costBase^(2*b)) costBase, hq', ← mul_assoc, show 2*((costBase^4)^b*costBase^2) =
        (2*costBase^2)*(costBase^4)^b by ring]
    exact mul_le_mul (by norm_num) hr (by positivity) (by positivity)

private theorem growth_ratio_envelope {a b c : ℝ} (ha : 1/2 < a) (hb : b ≤ 1) (hc : 0 < c)
    (hg : ∀ m l : ℕ, ∀ t ∈ Icc a b,
      c * (7/8:ℝ)^l * energyIncrement m t ≤ energyIncrement (m+l) t) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ∀ t ∈ Icc a b,
      energy (k+1) t / energyIncrement k t ≤ M * (k+1) * growthBase^k := by
  let L := 2/(a-1/2)
  have hL : 0 ≤ L := div_nonneg (by norm_num) (by linarith)
  refine ⟨(L+2)/c, by positivity, ?_⟩
  intro k t ht
  have hl := ha.trans_le ht.1
  have hu := ht.2.trans hb
  have hD := energyIncrement_pos k hl hu
  have hg' (j : ℕ) (hj : j ≤ k) :
      c * energyIncrement j t ≤ growthBase^k * energyIncrement k t := by
    have hh := mul_le_mul_of_nonneg_left (hg j (k-j) t ht)
      (pow_nonneg (by norm_num : 0 ≤ growthBase) (k-j))
    rw [Nat.add_sub_of_le hj,
      show growthBase^(k-j) * (c * (7/8:ℝ)^(k-j) * energyIncrement j t) =
        (growthBase*(7/8:ℝ))^(k-j) * (c*energyIncrement j t) by rw [mul_pow]; ring] at hh
    norm_num [growthBase] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : 1 ≤ growthBase) (Nat.sub_le k j)) hD.le)
  have hd₀ : 1 ≤ L * energyIncrement 0 t := by
    rw [energyIncrement_zero hl.le hu]
    unfold L
    have hden : 0 < 1+t := by linarith
    rw [div_mul_div_comm, le_div_iff₀ (mul_pos (by linarith) hden), one_mul]
    nlinarith only [mul_le_mul_of_nonneg_left (by linarith : 1+t ≤ 2)
      (by linarith : 0 ≤ a-1/2), ht.1]
  have hsum : c * (∑ j ∈ range (k+1), energyIncrement j t) ≤
      ((k:ℝ)+1)*(growthBase^k * energyIncrement k t) := by
    rw [mul_sum]
    simpa using sum_le_sum (s := range (k+1)) (fun j hj => hg' j (by simpa using mem_range.mp hj))
  rw [div_le_iff₀ hD, energy_eq_sum]
  have hbase : c ≤ L*(growthBase^k * energyIncrement k t) := by
    nlinarith only [mul_le_mul_of_nonneg_right hd₀ hc.le, mul_le_mul_of_nonneg_left (hg' 0 (Nat.zero_le _)) hL]
  apply (mul_le_mul_iff_right₀ hc).mp
  have hmon : L*(growthBase^k*energyIncrement k t) ≤
      (k+1:ℝ)*(L*(growthBase^k*energyIncrement k t)) := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg k) (show 0 ≤ L*(growthBase^k*energyIncrement k t) by positivity)]
  field_simp [hc.ne']
  nlinarith only [hbase,hsum,hmon]

private theorem cost_young {R M s X δ : ℝ} (hR : 0 ≤ R) (hRM : R ≤ M) (hd : 0 < δ) :
    R*s*X ≤ δ*R + (M*s^2/δ)*X^2 := by
  have hy : s*X ≤ δ+(s*X)^2/δ := by
    apply (le_of_mul_le_mul_right _ hd)
    rw [add_mul, div_mul_cancel₀ _ hd.ne']
    nlinarith only [sq_nonneg (δ-s*X), sq_nonneg δ, sq_nonneg (s*X)]
  calc
    _ ≤ R*(δ+(s*X)^2/δ) := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hy hR
    _ ≤ δ*R + M*((s*X)^2/δ) := by
      rw [mul_add, mul_comm R δ]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hRM (div_nonneg (sq_nonneg _) hd.le)) _
    _ = _ := by ring


private theorem summable_cost_bootstrap (A B : ℕ → ℝ) (hA : ∀ k, 0 ≤ A k) (hB : ∀ k, 0 ≤ B k)
    {C H : ℝ} (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hcost : ∀ k : ℕ, B k ≤ costBase^k * A k + C*((k:ℝ)+1)*costBase^k)
    (hstep : ∀ k, A (k+1) ≤ A k + H + B k) : Summable B := by
  let S (k : ℕ) := ∑ i ∈ range k, costBase^i
  have hS (k) : S k ≤ 100 := by
    have hh := geom_sum_mul_neg costBase k
    change (S k)*(1-costBase) = 1-costBase^k at hh
    rw [show 1-costBase = 1/100 by norm_num] at hh
    linarith only [hh, show 0 ≤ costBase^k by positivity]
  have hk (k : ℕ) : ((k:ℝ)+1)*costBase^k ≤ 101 := by
    have hh : (k:ℝ)*costBase^k ≤ S k := by
      simpa [S] using sum_le_sum (s := range k) (f := fun _ => costBase^k)
        (g := fun i => costBase^i) (fun i hi => pow_le_pow_of_le_one
          (by norm_num : 0 ≤ costBase) (by norm_num : costBase ≤ 1) (mem_range.mp hi).le)
    linarith only [hh,hS k,pow_le_one₀ (by norm_num : 0 ≤ costBase) (by norm_num : costBase ≤ 1) (n:=k)]
  let D := H + 101*C
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hbound (k : ℕ) : A k ≤ (A 0+D*k)*Real.exp (S k) := by
    induction k with
    | zero => simp [S]
    | succ k ih =>
      have hs : A (k+1) ≤ (1+costBase^k)*A k+D := by
        dsimp [D]
        nlinarith only [hstep k, hcost k, mul_le_mul_of_nonneg_left (hk k) hC]
      have hp : 1+costBase^k ≤ Real.exp (costBase^k) := by linarith only [Real.add_one_le_exp (costBase^k)]
      have he : 1 ≤ Real.exp (S k + costBase^k) := Real.one_le_exp (by dsimp [S]; positivity)
      have hpow := mul_le_mul hp ih (hA k) (Real.exp_pos _).le
      rw [show S (k+1) = S k + costBase^k from sum_range_succ _ _, Real.exp_add]
      rw [Real.exp_add] at he
      push_cast
      nlinarith only [hs, hpow, mul_le_mul_of_nonneg_right he hD]
  let V := Real.exp 100
  have hb (k : ℕ) : A k ≤ (A 0+D*k)*V :=
    (hbound k).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hS k)) (by positivity [hA 0]))
  have hg := summable_geometric_of_norm_lt_one (by norm_num [Real.norm_eq_abs] : ‖costBase‖ < 1)
  have hj := summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num [Real.norm_eq_abs] : ‖costBase‖ < 1)
  apply Summable.of_nonneg_of_le hB (f := fun k : ℕ =>
    (A 0*V+C)*costBase^k + (D*V+C)*((k:ℝ)*costBase^k)) _
    ((hg.mul_left _).add (by simpa only [pow_one] using hj.mul_left (D*V+C)))
  intro k
  nlinarith only [hcost k, mul_le_mul_of_nonneg_left (hb k) (show 0 ≤ costBase^k by positivity)]

private def rowRatio (k : ℕ) (t : ℝ) := energy k t / energyIncrement k t + 2

private theorem rowRatio_eq (k : ℕ) {t : ℝ} (hl : 1/2 < t) (hu : t ≤ 1) :
    rowRatio k t = energy (k+1) t / energyIncrement k t := by
  have hD := (energyIncrement_pos k hl hu).ne'
  have he : energy (k+1) t = energy k t + 2*energyIncrement k t := by unfold energyIncrement; ring
  rw [rowRatio, he, add_div, mul_div_cancel_right₀ _ hD]

private theorem rowCost_le_relative (k m : ℕ) {t s : ℝ} (hl : 1/2 < t) (hu : t ≤ 1)
    (hs : energyIncrement m t ≤ s*energyIncrement (k+1) t) :
    recipCost t k ≤ rowRatio k t * s *
      |(energyIncrement (k+1) t-energyIncrement k t)/energyIncrement m t| := by
  have hd := energyIncrement_pos k hl hu
  have he := energyIncrement_pos (k+1) hl hu
  have hm := energyIncrement_pos m hl hu
  have hr : 0 ≤ rowRatio k t := by rw [rowRatio_eq k hl hu]; exact div_nonneg (by linarith [energy_ge_one (k+1) t]) hd.le
  rw [abs_div,abs_of_pos hm]
  have hi : 1/energyIncrement (k+1) t ≤ s/energyIncrement m t := by
    rw [div_le_div_iff₀ he hm, one_mul]; exact hs
  let X := |energyIncrement (k+1) t-energyIncrement k t|
  have hX : 0 ≤ X := abs_nonneg _
  have h : recipCost t k ≤ rowRatio k t * (1/energyIncrement (k+1) t) * X := by
    unfold recipCost
    rw [rowRatio_eq k hl hu]
    apply le_trans (mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _))
      (by linarith [energy_ge_one (k+1) t]))
    apply le_of_eq
    rw [show 1/energyIncrement (k+1) t - 1/energyIncrement k t =
      -(energyIncrement (k+1) t-energyIncrement k t)/(energyIncrement (k+1) t*energyIncrement k t) by
      field_simp; ring, abs_div, abs_neg, abs_of_pos (mul_pos he hd)]
    unfold X
    field_simp
  apply h.trans
  calc
    _ ≤ rowRatio k t * (s/energyIncrement m t) * X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hr) hX
    _ = _ := by dsimp [X]; ring


/-- Continuous certified rows: the uniform growth estimate and the relative square
estimate on the same interval imply summability of the actual positive costs. -/
theorem summable_recipCost_of_growth_relativeSquare {a b c C : ℝ}
    (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1) (hc : 0 < c) (hC : 0 ≤ C)
    (hg : ∀ m l : ℕ, ∀ t ∈ Icc a b,
      c * (7/8:ℝ)^l * energyIncrement m t ≤ energyIncrement (m+l) t)
    (hrel : ∀ m l : ℕ, l ≤ m →
      (∫ t in a..b, ((energyIncrement (m+l+1) t - energyIncrement (m+l) t) /
        energyIncrement m t)^2) ≤ C*(9/16:ℝ)^l) :
    Summable (fun k : ℕ => ∫ t in a..b, recipCost t k) := by
  obtain ⟨M,hM,hbound⟩ := growth_ratio_envelope ha hb hc hg
  let A (k : ℕ) := ∫ t in a..b, rowRatio k t
  let B (k : ℕ) := ∫ t in a..b, recipCost t k
  have hp (k t) (ht : t ∈ Icc a b) := energyIncrement_pos k (ha.trans_le ht.1) (ht.2.trans hb)
  have hnn (k t) (ht : t ∈ Icc a b) : 0 ≤ rowRatio k t := by
    rw [rowRatio_eq k (ha.trans_le ht.1) (ht.2.trans hb)]
    exact div_nonneg (by linarith [energy_ge_one (k+1) t]) (hp k t ht).le
  have hJ : Icc a b ⊆ Icc (1/2:ℝ) 1 := Icc_subset_Icc ha.le hb
  have hD (k) := (continuousOn_energyIncrement k).mono hJ
  have hR (k) : IntervalIntegrable (rowRatio k) volume a b :=
    ((((continuousOn_energy k).mono hJ).div (hD k) (fun t ht => (hp k t ht).ne')).add
      (continuousOn_const (c:=2))).intervalIntegrable_of_Icc hab
  apply summable_cost_bootstrap A B (fun k => intervalIntegral.integral_nonneg hab (hnn k))
    (fun k => intervalIntegral.integral_nonneg_of_forall hab (fun t => recipCost_nonneg t k))
    (C := 2*M*C/c^2) (by positivity) (H := 2*(b-a)) (by linarith)
  · intro k
    let l := k/2
    let m := k-l
    have hml : m+l = k := by dsimp [m,l]; omega
    have hle : l ≤ m := by dsimp [m,l]; omega
    let X (t : ℝ) := (energyIncrement (k+1) t - energyIncrement k t)/energyIncrement m t
    let δ := costBase^k
    let U := M*((k:ℝ)+1)*growthBase^k
    let s := growthBase^(l+1)/c
    have hU : 0 ≤ U := by dsimp [U]; positivity
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hX : IntervalIntegrable (fun t => X t ^ 2) volume a b :=
      (((hD (k+1)).sub (hD k)).div (hD m) (fun t ht => (hp m t ht).ne') |>.pow 2).intervalIntegrable_of_Icc hab
    have hs (t) (ht : t ∈ Icc a b) : energyIncrement m t ≤ s*energyIncrement (k+1) t := by
      have he := hg m (l+1) t ht
      rw [← Nat.add_assoc, hml] at he
      have hh := mul_le_mul_of_nonneg_left he (pow_nonneg (by norm_num : 0 ≤ growthBase) (l+1))
      rw [show growthBase^(l+1) * (c*(7/8:ℝ)^(l+1)*energyIncrement m t) =
        (growthBase*(7/8:ℝ))^(l+1) * (energyIncrement m t * c) by rw [mul_pow]; ring,
        show growthBase*(7/8:ℝ) = 1 by norm_num, one_pow, one_mul] at hh
      dsimp only [s]
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      exact hh
    have hcost (t) (ht : t ∈ Icc a b) :
        recipCost t k ≤ δ*rowRatio k t + (U*s^2/δ)*(X t)^2 := by
      have hh := rowCost_le_relative k m (ha.trans_le ht.1) (ht.2.trans hb) (hs t ht)
      have he := hbound k t ht
      rw [← rowRatio_eq k (ha.trans_le ht.1) (ht.2.trans hb)] at he
      exact hh.trans (by simpa only [sq_abs, X] using
        (cost_young (s:=s) (X:=|X t|) (hnn k t ht) he hδ))
    have hi := intervalIntegral.integral_mono_on hab (intervalIntegrable_recipCost k ha hab hb)
      (((hR k).const_mul δ).add (hX.const_mul (U*s^2/δ))) hcost
    rw [intervalIntegral.integral_add ((hR k).const_mul δ) (hX.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
    have hL : (∫ t in a..b, (X t)^2) ≤ C*(9/16:ℝ)^l := by
      simpa only [X,hml] using hrel m l hle
    have hscale : U*s^2/δ*(C*(9/16:ℝ)^l) ≤ (2*M*C/c^2)*((k:ℝ)+1)*δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hδ]
      let V := M*C*((k:ℝ)+1)/c^2
      have hV : 0 ≤ V := by dsimp [V]; positivity
      have hh := mul_le_mul_of_nonneg_left (equal_split_decay k) hV
      dsimp only [U,s,δ,V,l] at *
      convert hh using 1 <;> ring
    exact hi.trans (add_le_add_right
      ((mul_le_mul_of_nonneg_left hL (div_nonneg (mul_nonneg hU (sq_nonneg _)) hδ.le)).trans hscale) _)
  · intro k
    have hpt (t) (ht : t ∈ Icc a b) : rowRatio (k+1) t ≤ rowRatio k t + 2 + recipCost t k := by
      have hr := reciprocal_step k (ha.trans_le ht.1) (ht.2.trans hb)
      have hh := mul_le_mul_of_nonneg_left (le_max_left
        (1 / energyIncrement (k+1) t - 1 / energyIncrement k t) 0)
        (show 0 ≤ energy (k+1) t by linarith [energy_ge_one (k+1) t])
      unfold rowRatio recipCost
      linarith only [hr, hh]
    have hi := intervalIntegral.integral_mono_on hab (hR (k+1))
      (((hR k).add (intervalIntegrable_const (c := (2:ℝ)))).add
        (intervalIntegrable_recipCost k ha hab hb)) hpt
    rw [intervalIntegral.integral_add ((hR k).add intervalIntegrable_const) (intervalIntegrable_recipCost k ha hab hb),
      intervalIntegral.integral_add (hR k) intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul, mul_comm (b-a) 2] at hi
    exact hi

end Favard
