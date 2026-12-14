import Favard.BalancedHistoryTransfer

/-! Finite Hölder comparison for the tilted laws, with arbitrary common prefixes. -/
noncomputable section
open Finset
namespace Favard.BalancedSchedule

private theorem sum_mix {ι : Type*} [Fintype ι] {f g : ι → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (∑ i, (f i)^a*(g i)^b) ≤ (∑ i, f i)^a*(∑ i, g i)^b := by
  have hab' : (a⁻¹).HolderConjugate (b⁻¹) := Real.holderConjugate_iff.mpr
    ⟨(one_lt_inv₀ ha).mpr (by linarith),by simpa using hab⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s:=univ)
    (f:=fun i => (f i)^a) (g:=fun i => (g i)^b) hab'
    (fun i _ => Real.rpow_nonneg (hf i) _) (fun i _ => Real.rpow_nonneg (hg i) _)
  have hf' (i : ι) : ((f i)^a)^(a⁻¹) = f i := by
    rw [← Real.rpow_mul (hf i),mul_inv_cancel₀ ha.ne',Real.rpow_one]
  have hg' (i : ι) : ((g i)^b)^(b⁻¹) = g i := by
    rw [← Real.rpow_mul (hg i),mul_inv_cancel₀ hb.ne',Real.rpow_one]
  simpa only [hf',hg',one_div,inv_inv] using h

def discrepancy (i j k : ℤ) (a b : ℝ) : ℝ :=
  a*tiltPsi i+b*tiltPsi j-tiltPsi k

private theorem tiltCoeff_mix {i j k : ℤ} {a b : ℝ}
    (hab : a+b=1) (hk : (k:ℝ)=a*i+b*j) (x y : Fin 3) :
    4*tiltMass k x y = Real.exp (discrepancy i j k a b) *
       (4*tiltMass i x y)^a * (4*tiltMass j x y)^b := by
  let B := 4*baseMass x y
  let R := tiltFactor x y
  have hB : 0 < B := by dsimp [B]; positivity [baseMass_pos x y]
  have hR : 0 < R := tiltFactor_pos _ _
  have hform (l : ℤ) : 4*tiltMass l x y =
      B * R^((l:ℝ)/192)*Real.exp (-tiltPsi l) := by
    rw [tiltMass,tiltWeight,Real.exp_neg,exp_tiltPsi]
    dsimp only [B,R]; ring
  have hpow (l : ℤ) (r : ℝ) : (4*tiltMass l x y)^r =
      B^r*R^((l:ℝ)/192*r)*Real.exp (-tiltPsi l*r) := by
    rw [hform,Real.mul_rpow (mul_nonneg hB.le (Real.rpow_nonneg hR.le _)) (Real.exp_pos _).le,
      Real.mul_rpow hB.le (Real.rpow_nonneg hR.le _),← Real.rpow_mul hR.le,← Real.exp_mul]
  rw [hform k,hpow i a,hpow j b]
  rw [show (k:ℝ)/192 = (i:ℝ)/192*a+(j:ℝ)/192*b by rw [hk]; ring,
    Real.rpow_add hR]
  calc
    B * (R^((i:ℝ)/192*a)*R^((j:ℝ)/192*b))*Real.exp (-tiltPsi k) =
      (B^a*B^b)*(R^((i:ℝ)/192*a)*R^((j:ℝ)/192*b))*
        (Real.exp (discrepancy i j k a b)*Real.exp (-tiltPsi i*a)*Real.exp (-tiltPsi j*b)) := by
      rw [← Real.rpow_add hB, hab, Real.rpow_one, ← Real.exp_add, ← Real.exp_add]
      congr 1
      unfold discrepancy
      congr 1
      ring
    _ = _ := by ring

def mix (a b : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ := (f x)^a*(g x)^b

private theorem transfer_mix {i j k : ℤ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=1) (hk : (k:ℝ)=a*i+b*j) (u : ℝ)
    {f g : ℝ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    tiltTransfer u k (mix a b f g) ≤ fun x =>
      Real.exp (discrepancy i j k a b)*mix a b (tiltTransfer u i f) (tiltTransfer u j g) x := by
  intro x
  let F (d : Fin 3 × Fin 3) := 4*tiltMass i d.1 d.2*f (4*x+tiltShift u d.1 d.2)
  let G (d : Fin 3 × Fin 3) := 4*tiltMass j d.1 d.2*g (4*x+tiltShift u d.1 d.2)
  have hF (d) : 0 ≤ F d := by dsimp [F]; exact mul_nonneg (by positivity [tiltMass_pos i d.1 d.2]) (hf _)
  have hG (d) : 0 ≤ G d := by dsimp [G]; exact mul_nonneg (by positivity [tiltMass_pos j d.1 d.2]) (hg _)
  unfold tiltTransfer mix
  simp only [← Fintype.sum_prod_type']
  change _ ≤ Real.exp _*((∑ d, F d)^a*(∑ d, G d)^b)
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_mix ha hb hab hF hG) (Real.exp_pos _).le)
  rw [mul_sum]
  apply sum_le_sum
  rintro ⟨d,e⟩ _
  dsimp only [F,G]
  rw [tiltCoeff_mix hab hk,Real.mul_rpow (by positivity [tiltMass_pos i d e]) (hf _),
    Real.mul_rpow (by positivity [tiltMass_pos j d e]) (hg _)]
  exact le_of_eq (by ring)

private theorem run_mix_same (u : ℝ) (P : List ℤ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    {f g : ℝ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    run u P (mix a b f g) ≤ mix a b (run u P f) (run u P g) := by
  induction P with
  | nil => exact le_rfl
  | cons h P ih =>
    have hk : (h:ℝ) = a*h+b*h := by rw [← add_mul,hab,one_mul]
    have hdisc : discrepancy h h h a b = 0 := by unfold discrepancy; rw [← add_mul,hab,one_mul,sub_self]
    apply (tiltTransfer_mono u h ih).trans
    intro x
    simpa only [run,hdisc,Real.exp_zero,one_mul] using transfer_mix ha hb hab hk u
      (run_nonneg u P hf) (run_nonneg u P hg) x

private theorem run_mix_replicate {i j k : ℤ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (hk : (k:ℝ)=a*i+b*j)
    (u : ℝ) (n : ℕ) :
    run u (List.replicate n k) tent ≤ fun x =>
      Real.exp (n*discrepancy i j k a b)*
      mix a b (run u (List.replicate n i) tent) (run u (List.replicate n j) tent) x := by
  have ht : 0 ≤ tent := fun x => le_max_right _ _
  induction n with
  | zero =>
    intro x
    change tent x ≤ Real.exp (0*_) * ((tent x)^a*(tent x)^b)
    rw [zero_mul,Real.exp_zero,one_mul,← Real.rpow_add_of_nonneg (ht _) ha.le hb.le,hab,Real.rpow_one]
  | succ n ih =>
    simp only [List.replicate_succ,run]
    apply (tiltTransfer_mono u k ih).trans
    rw [tiltTransfer_smul]
    intro x
    apply (mul_le_mul_of_nonneg_left
      (transfer_mix ha hb hab hk u (run_nonneg u _ ht) (run_nonneg u _ ht) x) (Real.exp_pos _).le).trans
    rw [← mul_assoc,← Real.exp_add, Nat.cast_succ,add_mul,one_mul]

/-- The history-rate Hölder inequality in multiplicative form, valid also at zero rates. -/
theorem historyD_mix {i j k : ℤ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (hk : (k:ℝ)=a*i+b*j)
    (P : List ℤ) (n : ℕ) (t : ℝ) :
    historyD (P++List.replicate n k) t ≤ Real.exp (n*discrepancy i j k a b) *
      (historyD (P++List.replicate n i) t)^a * (historyD (P++List.replicate n j) t)^b := by
  let u := normShift t
  let x := 3-u-u
  have ht : 0 ≤ tent := fun _ => le_max_right _ _
  have h₁ := run_mono u P (run_mix_replicate ha hb hab hk u n)
  rw [run_smul] at h₁
  have h₂ := run_mix_same u P ha hb hab (run_nonneg u (List.replicate n i) ht)
    (run_nonneg u (List.replicate n j) ht)
  simp only [historyD,run_append]
  calc
    _ ≤ (1/4)* (Real.exp (n*discrepancy i j k a b)*
      run u P (mix a b (run u (List.replicate n i) tent) (run u (List.replicate n j) tent)) x) :=
      mul_le_mul_of_nonneg_left (h₁ x) (by norm_num)
    _ ≤ (1/4)*(Real.exp (n*discrepancy i j k a b)*
      mix a b (run u P (run u (List.replicate n i) tent)) (run u P (run u (List.replicate n j) tent)) x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h₂ x) (Real.exp_pos _).le) (by norm_num)
    _ = _ := by
      have hi := run_nonneg u P (run_nonneg u (List.replicate n i) ht) x
      have hj := run_nonneg u P (run_nonneg u (List.replicate n j) ht) x
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/4) hi,
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/4) hj]
      unfold mix
      nth_rw 1 [show (1/4:ℝ) = (1/4:ℝ)^a*(1/4:ℝ)^b by
        rw [← Real.rpow_add (by norm_num : (0:ℝ) < 1/4),hab,Real.rpow_one]]
      ring

theorem historyR_mix {i j k : ℤ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (hk : (k:ℝ)=a*i+b*j)
    (P : List ℤ) (n : ℕ) {t : ℝ} (ht : 1/2 < t) (hu : t ≤ 1) :
    historyR P k n t ≤ Real.exp (n*discrepancy i j k a b) *
      (historyR P i n t)^a * (historyR P j n t)^b := by
  have hp := historyD_pos P ht hu
  unfold historyR
  rw [Real.div_rpow (historyD_nonneg _ _) hp.le,Real.div_rpow (historyD_nonneg _ _) hp.le,
    mul_assoc (Real.exp _),div_mul_div_comm,mul_div_assoc',← Real.rpow_add hp,hab,Real.rpow_one]
  simpa only [mul_assoc] using div_le_div_of_nonneg_right (historyD_mix ha hb hab hk P n t) hp.le

/-- The lower recurrence comparison in (10) for the actual tilted run rates. -/
theorem historyR_lower_compare {i h k : ℤ} {alpha : ℝ}
    (ha : 0 < alpha) (hk : (i:ℝ)+alpha*h=(1+alpha)*k)
    (P : List ℤ) (n : ℕ) {t : ℝ} (ht : 1/2 < t) (hu : t ≤ 1) :
    Real.exp (-(tiltPsi i+alpha*tiltPsi h-(1+alpha)*tiltPsi k)*n) *
      (historyR P k n t)^(1+alpha)/(historyR P h n t)^alpha ≤ historyR P i n t := by
  let A := 1+alpha
  let a := 1/A
  let b := alpha/A
  have hA : 0 < A := by dsimp [A]; linarith
  have ha' : 0 < a := one_div_pos.mpr hA
  have hb' : 0 < b := div_pos ha hA
  have hab : a+b=1 := by dsimp [a,b,A]; field_simp
  have hk' : (k:ℝ)=a*i+b*h := by
    dsimp only [a,b]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,one_mul]
    exact (eq_div_iff hA.ne').mpr (by dsimp [A]; linarith only [hk])
  have hmix := historyR_mix ha' hb' hab hk' P n ht hu
  have hP (j : ℤ) : 0 < historyR P j n t := historyR_pos P j n ht hu
  have hpow := Real.rpow_le_rpow (hP k).le hmix hA.le
  have h₁ : a*A = 1 := by dsimp [a]; field_simp
  have h₂ : b*A = alpha := by dsimp [b]; field_simp
  have hc : ((n:ℝ)*discrepancy i h k a b)*A =
      (tiltPsi i+alpha*tiltPsi h-(1+alpha)*tiltPsi k)*n := by
    dsimp [discrepancy, a, b, A]
    field_simp
  rw [Real.mul_rpow (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hP i).le _))
    (Real.rpow_nonneg (hP h).le _),
    Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg (hP i).le _),
    ← Real.exp_mul, hc, ← Real.rpow_mul (hP i).le, h₁, Real.rpow_one,
    ← Real.rpow_mul (hP h).le, h₂] at hpow
  have hPh : 0 < (historyR P h n t)^alpha := Real.rpow_pos_of_pos (hP h) _
  apply (div_le_iff₀ hPh).mpr
  apply (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le).trans_eq
  rw [show -(tiltPsi i+alpha*tiltPsi h-(1+alpha)*tiltPsi k)*n =
      -((tiltPsi i+alpha*tiltPsi h-(1+alpha)*tiltPsi k)*n) by ring,← mul_assoc,← mul_assoc,
    ← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

theorem tilt_discrepancy_nonneg {i j k : ℤ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (hk : (k:ℝ)=a*i+b*j) :
    0 ≤ discrepancy i j k a b := by
  have hConst (h : ℤ) : tiltTransfer 0 h (fun _ => 1) 0 = 4 := by
    unfold tiltTransfer
    simp only [mul_one,← Finset.mul_sum,tiltMass_sum,mul_one]
  have h := transfer_mix ha hb hab hk 0 (f:=fun _ => 1) (g:=fun _ => 1)
    (by intro; norm_num) (by intro; norm_num) 0
  have hm : mix a b (fun _ => 1) (fun _ => 1) = fun _ => 1 := by
    funext x
    simp [mix]
  rw [hm] at h
  simp only [mix,hConst] at h
  rw [show (4:ℝ)^a*(4:ℝ)^b = 4 by
    rw [← Real.rpow_add (by norm_num),hab,Real.rpow_one]] at h
  exact Real.one_le_exp_iff.mp (by linarith)

end Favard.BalancedSchedule
