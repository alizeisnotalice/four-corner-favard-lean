import Favard.SignedTripleMainNear

/-! Two native split levels for the signed cubic with a fixed short-suffix cutoff. -/
noncomputable section
open MeasureTheory Set Filter Finset
namespace Favard.SignedTripleMain
open TripleGeometry TriplePatterns

def remainderPair (e f : Bool) (q l : ℕ) (t x : ℝ) :=
  pulse e (l+q) t x*pulse f (l+q) t x -
    copy q t (fun u => pulse e l t u*pulse f l t u) x

def pairAt (e f : Bool) (j s : ℕ) (t : ℝ) : ℝ → ℝ :=
  copy j t (fun x => pulse e s t (left t x)*pulse f s t (right t x))

def chartAt (e f h : Bool) (j s : ℕ) (t x : ℝ) : ℝ :=
  pairAt e f j s t (left t x)*pulse h (j+1+s) t (right t x)

private theorem shifted_ae {P : ℝ → Prop} (hP : ∀ᵐ x, P x) (a : ℝ) :
    ∀ᵐ x : ℝ, P (4*x-a) := by
  have h := ((measurePreserving_add_right (volume : Measure ℝ) (-a)).quasiMeasurePreserving.comp
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (r := (4:ℝ)) (by norm_num))).ae hP
  simpa only [Function.comp_apply,sub_eq_add_neg,smul_eq_mul] using h

private theorem four_congr {F G : ℝ → ℝ} (h : F =ᵐ[volume] G) (t : ℝ) :
    fourCopies t F =ᵐ[volume] fourCopies t G := by
  filter_upwards [shifted_ae h 0, shifted_ae h (normShift t),
    shifted_ae h (3-normShift t), shifted_ae h 3] with x a b c d
  simp only [sub_zero] at a
  simp only [fourCopies,a,b,c,d]

private theorem copy_off {F : ℝ → ℝ} (hF : ∀ x ∉ Icc (0:ℝ) 1, F x = 0)
    {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) (n : ℕ) :
    ∀ x ∉ Icc (0:ℝ) 1, copy n t F x=0 := by
  have hd : 0 < 1+t := by linarith
  have h₁ : 1 ≤ normShift t := (le_div_iff₀ hd).2 (by linarith)
  have h₂ : normShift t ≤ 3/2 := (div_le_iff₀ hd).2 (by linarith)
  induction n with
  | zero => exact hF
  | succ n ih =>
    intro x hx
    have h (a : ℝ) (ha : a ∈ Icc (0:ℝ) 3) : 4*x-a ∉ Icc (0:ℝ) 1 :=
      fun hh => hx ⟨by linarith [ha.1,hh.1],by linarith [ha.2,hh.2]⟩
    have hz := ih _ (h 0 (by norm_num))
    simp only [sub_zero] at hz
    rw [copy_succ]
    have ha := ih _ (h (normShift t) ⟨by linarith,by linarith⟩)
    have hb := ih _ (h (3-normShift t) ⟨by linarith,by linarith⟩)
    have hc := ih _ (h 3 (by norm_num))
    simp only [fourCopies,hz,ha,hb,hc,add_zero]

private theorem child_support_cases {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    ∀ᵐ x : ℝ, (left t x ∉ Icc (0:ℝ) 1 ∧ right t x ∉ Icc (0:ℝ) 1 ∧ 4*x-3 ∉ Icc (0:ℝ) 1) ∨
      (4*x ∉ Icc (0:ℝ) 1 ∧ 4*x-3 ∉ Icc (0:ℝ) 1) ∨
      (4*x ∉ Icc (0:ℝ) 1 ∧ left t x ∉ Icc (0:ℝ) 1 ∧ right t x ∉ Icc (0:ℝ) 1) := by
  have hd : 0 < 1+t := by linarith
  have h₁ : 1 ≤ normShift t := (le_div_iff₀ hd).2 (by linarith)
  have h₂ : normShift t ≤ 3/2 := (div_le_iff₀ hd).2 (by linarith)
  filter_upwards [volume.ae_ne (1/4:ℝ),volume.ae_ne (3/4:ℝ)] with x hx hy
  rcases lt_or_gt_of_ne hx with hx'|hx'
  · left
    constructor
    · intro hz; linarith [hz.1,show left t x=4*x-normShift t from rfl]
    constructor
    · intro hz; linarith [hz.1,show right t x=4*x-(3-normShift t) from rfl]
    · intro hz; linarith [hz.1]
  rcases lt_or_gt_of_ne hy with hy'|hy'
  · exact Or.inr (Or.inl ⟨by intro hz; linarith [hz.2],by intro hz; linarith [hz.1]⟩)
  · right; right
    constructor
    · intro hz; linarith [hz.2]
    constructor
    · intro hz; linarith [hz.2,show left t x=4*x-normShift t from rfl]
    · intro hz; linarith [hz.2,show right t x=4*x-(3-normShift t) from rfl]

private theorem pair_step {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) (e f : Bool) (q l : ℕ) :
    ∀ᵐ x : ℝ, remainderPair e f (q+1) l t x =
      fourCopies t (remainderPair e f q l t) x +
      pairAt e f 0 (l+q) t x + pairAt f e 0 (l+q) t x := by
  filter_upwards [child_support_cases hl hu] with x hx
  simp only [left,right] at hx
  have hzero {w : ℝ} (hw : w ∉ Icc (0:ℝ) 1) :
      pulse e (l+q) t w=0 ∧ pulse f (l+q) t w=0 :=
    ⟨pulse_off hl hu e _ hw,pulse_off hl hu f _ hw⟩
  have hz (a b : Bool) (v : ℝ) :
      pairAt a b 0 (l+q) t v = pulse a (l+q) t (left t v)*pulse b (l+q) t (right t v) := rfl
  simp only [remainderPair, Nat.add_succ, pulse_succ, copy_succ, fourCopies, hz, left,right]
  rcases hx with ⟨ha,hb,hc⟩|⟨ha,hb⟩|⟨ha,hb,hc⟩
  all_goals
    have a := hzero ha
    have b := hzero hb
    first
    | have c := hzero hc
      simp only [a.1,a.2,b.1,b.2,c.1,c.2]
      ring
    | simp only [a.1,a.2,b.1,b.2]
      ring

private theorem far_step {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) (q l : ℕ) :
    ∀ᵐ x : ℝ, far (q+1) l t x = fourCopies t (far q l t) x +
      (remainderPair false false q l t (left t x)*pulse true (l+q) t (right t x) +
       remainderPair false false q l t (right t x)*pulse true (l+q) t (left t x)) +
      2*(remainderPair true false q l t (left t x)*pulse false (l+q) t (right t x) +
         remainderPair true false q l t (right t x)*pulse false (l+q) t (left t x)) := by
  have hD : ∀ x ∉ Icc (0:ℝ) 1, copy q t (fun u => (pulse false l t u)^2) x=0 :=
    copy_off (fun u h => by simp [pulse_off hl hu false l h]) hl hu q
  have hJD : ∀ x ∉ Icc (0:ℝ) 1, copy q t (fun u => pulse true l t u*pulse false l t u) x=0 :=
    copy_off (fun u h => by simp [pulse_off hl hu true l h]) hl hu q
  filter_upwards [child_support_cases hl hu] with x hx
  simp only [left,right] at hx
  have hzero {w : ℝ} (hw : w ∉ Icc (0:ℝ) 1) :
      pulse true (l+q) t w=0 ∧ pulse false (l+q) t w=0 ∧
      copy q t (fun u => (pulse false l t u)^2) w=0 ∧
      copy q t (fun u => pulse true l t u*pulse false l t u) w=0 :=
    ⟨pulse_off hl hu true _ hw,pulse_off hl hu false _ hw,hD w hw,hJD w hw⟩
  have hsq : (fun u => pulse false l t u*pulse false l t u) =
      fun u => (pulse false l t u)^2 := by funext u; ring
  simp only [far, near, remainderPair, Nat.add_succ, pulse_succ, copy_succ, fourCopies,left,right,hsq]
  rcases hx with ⟨ha,hb,hc⟩|⟨ha,hb⟩|⟨ha,hb,hc⟩
  · obtain ⟨a₁,a₂,a₃,a₄⟩ := hzero ha
    obtain ⟨b₁,b₂,b₃,b₄⟩ := hzero hb
    obtain ⟨c₁,c₂,c₃,c₄⟩ := hzero hc
    simp only [a₁,a₂,a₃,a₄,b₁,b₂,b₃,b₄,c₁,c₂,c₃,c₄]
    ring
  · obtain ⟨a₁,a₂,a₃,a₄⟩ := hzero ha
    obtain ⟨b₁,b₂,b₃,b₄⟩ := hzero hb
    simp only [a₁,a₂,a₃,a₄,b₁,b₂,b₃,b₄]
    ring
  · obtain ⟨a₁,a₂,a₃,a₄⟩ := hzero ha
    obtain ⟨b₁,b₂,b₃,b₄⟩ := hzero hb
    obtain ⟨c₁,c₂,c₃,c₄⟩ := hzero hc
    simp only [a₁,a₂,a₃,a₄,b₁,b₂,b₃,b₄,c₁,c₂,c₃,c₄]
    ring

theorem remainderPair_by_split (e f : Bool) (q l : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    remainderPair e f q l t =ᵐ[volume] fun x =>
      ∑ s ∈ Finset.range q, (pairAt e f (q-1-s) (l+s) t x + pairAt f e (q-1-s) (l+s) t x) := by
  induction q with
  | zero =>
    exact ae_of_all _ fun x => by simp [remainderPair,copy]
  | succ q ih =>
    filter_upwards [pair_step hl hu e f q l,
      four_congr (F := remainderPair e f q l t) ih t] with x h₁ h₂
    rw [h₁,h₂,Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel,Nat.sub_self,add_assoc]
    congr 1
    unfold fourCopies
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [show q-s=(q-1-s)+1 by have := Finset.mem_range.mp hs; omega]
    simp only [pairAt,copy_succ,fourCopies]
    ring

private theorem band_reflect (a b : ℝ) :
    (fun x => changeBand a b (1-x)) =ᵐ[volume] changeBand (1-b) (1-a) := by
  filter_upwards [volume.ae_ne (1-a), volume.ae_ne (1-b)] with x ha hb
  have h : 1-x ∈ Ioc a b ↔ x ∈ Ioc (1-b) (1-a) := by
    constructor
    · rintro ⟨hl,hu⟩
      exact ⟨lt_of_le_of_ne (by linarith) (Ne.symm hb),by linarith⟩
    · rintro ⟨hl,hu⟩
      exact ⟨by rcases lt_or_gt_of_ne ha with hh|hh <;> linarith,by linarith⟩
  simp only [changeBand,Set.indicator,h]

private theorem copy_reflect {F : ℝ → ℝ} (hF : (fun x => F (1-x)) =ᵐ[volume] F)
    (n : ℕ) (t : ℝ) : (fun x => copy n t F (1-x)) =ᵐ[volume] copy n t F := by
  induction n with
  | zero => exact hF
  | succ n ih =>
    filter_upwards [shifted_ae ih 0, shifted_ae ih (normShift t),
      shifted_ae ih (3-normShift t), shifted_ae ih 3] with x ha hb hc hd
    simp only [sub_zero] at ha
    have h₁ : 4*(1-x) = 1-(4*x-3) := by ring
    have h₂ : 4*(1-x)-normShift t = 1-(4*x-(3-normShift t)) := by ring
    have h₃ : 4*(1-x)-(3-normShift t) = 1-(4*x-normShift t) := by ring
    have h₄ : 4*(1-x)-3 = 1-4*x := by ring
    change copy (n+1) t F (1-x) = copy (n+1) t F x
    simp only [copy_succ, fourCopies]
    rw [h₂,h₃,h₄,h₁,ha,hb,hc,hd]
    ring

private theorem pulse_reflect (e : Bool) (n : ℕ) (t : ℝ) :
    (fun x => pulse e n t (1-x)) =ᵐ[volume] pulse e n t := by
  apply copy_reflect _ n t
  let p := tilt t
  have ha : 1-(1/2+p/2)=1/2-p/2 := by ring
  have hb : 1-(1/2-p/2)=1/2+p/2 := by ring
  have hc : 1-(1/4+p/2)=3/4-p/2 := by ring
  have hd : 1-(1/4:ℝ)=3/4 := by norm_num
  have he : 1-(3/4:ℝ)=1/4 := by norm_num
  have hf : 1-(3/4-p/2)=1/4+p/2 := by ring
  filter_upwards [band_reflect (1/2-p/2) (1/2+p/2), band_reflect (1/4) (1/4+p/2),
    band_reflect (3/4-p/2) (3/4)] with x b d₁ d₂
  change signedResidualPulse e p (1-x) = signedResidualPulse e p x
  rw [ha,hb] at b
  rw [hc,hd] at d₁
  rw [he,hf] at d₂
  cases e <;> simp only [signedResidualPulse, birthPulse, deathPulse, b,d₁,d₂] <;> ring

private theorem remainderPair_reflect (e f : Bool) (q l : ℕ) (t : ℝ) :
    (fun x => remainderPair e f q l t (1-x)) =ᵐ[volume] remainderPair e f q l t := by
  let F (x : ℝ) := pulse e l t x*pulse f l t x
  have hF : (fun x => F (1-x)) =ᵐ[volume] F := by
    filter_upwards [pulse_reflect e l t,pulse_reflect f l t] with x a b
    simp only [F,a,b]
  filter_upwards [pulse_reflect e (l+q) t, pulse_reflect f (l+q) t, copy_reflect hF q t] with x a b c
  change pulse e (l+q) t (1-x)*pulse f (l+q) t (1-x)-copy q t F (1-x) =
    pulse e (l+q) t x*pulse f (l+q) t x-copy q t F x
  rw [a,b,c]

private theorem reflected_cross (e f h : Bool) (q l : ℕ) (t : ℝ) :
    (∫ x, remainderPair e f q l t (right t x)*pulse h (l+q) t (left t x)) =
      ∫ x, remainderPair e f q l t (left t x)*pulse h (l+q) t (right t x) := by
  let F (x : ℝ) := remainderPair e f q l t (left t x)*pulse h (l+q) t (right t x)
  have he (x : ℝ) : left t (1-x)=1-right t x ∧ right t (1-x)=1-left t x := by
    unfold left right; constructor <;> ring
  have hF : (fun x => F (1-x)) =ᵐ[volume]
      fun x => remainderPair e f q l t (right t x)*pulse h (l+q) t (left t x) := by
    filter_upwards [shifted_ae (remainderPair_reflect e f q l t) (3-normShift t),
      shifted_ae (pulse_reflect h (l+q) t) (normShift t)] with x a b
    change remainderPair e f q l t (1-right t x) = _ at a
    change pulse h (l+q) t (1-left t x) = _ at b
    change remainderPair e f q l t (left t (1-x))*pulse h (l+q) t (right t (1-x)) =
      remainderPair e f q l t (right t x)*pulse h (l+q) t (left t x)
    rw [(he x).1,(he x).2,a,b]
    rfl
  rw [← integral_congr_ae hF]
  exact integral_sub_left_eq_self (μ := (volume : Measure ℝ)) F 1

private theorem integral_shifted {F : ℝ → ℝ} (hF : Integrable F) (a : ℝ) :
    Integrable (fun x : ℝ => F (4*x-a)) :=
  (hF.comp_sub_right a).comp_mul_left' (by norm_num)

private theorem times_pulse {F : ℝ → ℝ} (hF : Integrable F) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1)
    (e : Bool) (n : ℕ) (a : ℝ) : Integrable (fun x => F x*pulse e n t (4*x-a)) := by
  refine hF.mul_bdd (integral_shifted (integrable_pulse e n t) a).aestronglyMeasurable
    (c := (4:ℝ)^n) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_pulse_le e n t _).trans ((pulse_majorant_le_Z hl hu n _).trans (Z_le_pow ..))

theorem integrable_chartAt {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) (e f h : Bool) (j s : ℕ) :
    Integrable (chartAt e f h j s t) := by
  have hi : Integrable (fun x => pulse e s t (left t x)*pulse f s t (right t x)) :=
    times_pulse (integral_shifted (integrable_pulse e s t) (normShift t)) hl hu f s (3-normShift t)
  have hp := (integrable_copy j (t := t) hi).1
  exact times_pulse (integral_shifted hp (normShift t)) hl hu h (j+1+s) (3-normShift t)

private theorem integrable_pulse_mul {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) (e f : Bool) (n : ℕ) :
    Integrable (fun x => pulse e n t x*pulse f n t x) := by
  simpa only [zero_mul,sub_zero,zero_add,show (4:ℝ) ≠ 0 by norm_num] using
    (integrable_pulse e n t).mul_bdd (integrable_pulse f n t).aestronglyMeasurable
      (c := (4:ℝ)^n) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]
        exact (abs_pulse_le f n t x).trans ((pulse_majorant_le_Z hl hu n x).trans (Z_le_pow ..)))

private theorem integrable_remainderPair {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) (e f : Bool) (q l : ℕ) :
    Integrable (remainderPair e f q l t) :=
  (integrable_pulse_mul hl hu e f (l+q)).sub
    (integrable_copy q (integrable_pulse_mul hl hu e f l)).1

private theorem outer_by_inner {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) (e f h : Bool) (q l : ℕ) :
    (∫ x, remainderPair e f q l t (left t x)*pulse h (l+q) t (right t x)) =
      ∑ s ∈ Finset.range q, ((∫ x, chartAt e f h (q-1-s) (l+s) t x) +
        (∫ x, chartAt f e h (q-1-s) (l+s) t x)) := by
  have hr := shifted_ae (remainderPair_by_split e f q l hl hu) (normShift t)
  have he : (fun x => remainderPair e f q l t (left t x)*pulse h (l+q) t (right t x)) =ᵐ[volume]
      fun x => ∑ s ∈ Finset.range q, (chartAt e f h (q-1-s) (l+s) t x +
        chartAt f e h (q-1-s) (l+s) t x) := by
    filter_upwards [hr] with x hx
    change remainderPair e f q l t (left t x) = _ at hx
    rw [hx,Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hindex : q-1-s+1+(l+s)=l+q := by have := Finset.mem_range.mp hs; omega
    simp only [chartAt, hindex, add_mul]
    rfl
  have hI (s : ℕ) : Integrable (fun x => chartAt e f h (q-1-s) (l+s) t x +
      chartAt f e h (q-1-s) (l+s) t x) :=
    (integrable_chartAt hl hu e f h _ _).add (integrable_chartAt hl hu f e h _ _)
  rw [integral_congr_ae he]
  calc
    _ = ∑ s ∈ Finset.range q, ∫ x, chartAt e f h (q-1-s) (l+s) t x +
        chartAt f e h (q-1-s) (l+s) t x :=
      integral_finsetSum (Finset.range q)
        (f := fun s x => chartAt e f h (q-1-s) (l+s) t x + chartAt f e h (q-1-s) (l+s) t x)
        (fun s _ => hI s)
    _ = _ := Finset.sum_congr rfl fun s _ =>
      integral_add (integrable_chartAt hl hu e f h _ _) (integrable_chartAt hl hu f e h _ _)

/-- The exact signed expansion over three distinct prefixes of length q. -/
theorem integral_far_by_split {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) (q l : ℕ) :
    Integrable (far q l t) ∧
    (∫ x, far q l t x) =
      4*∑ m ∈ Finset.range q, ∑ s ∈ Finset.range m,
        ((∫ x, chartAt false false true (m-1-s) (l+s) t x) +
         (∫ x, chartAt true false false (m-1-s) (l+s) t x) +
         (∫ x, chartAt false true false (m-1-s) (l+s) t x)) := by
  induction q with
  | zero =>
    have h : far 0 l t = fun _ => 0 := by
      funext x
      simp only [far, near, Nat.add_zero, copy, Function.iterate_zero, id_eq]
      ring
    simp [h]
  | succ q ih =>
    let A (x : ℝ) := remainderPair false false q l t (left t x)*pulse true (l+q) t (right t x)
    let B (x : ℝ) := remainderPair false false q l t (right t x)*pulse true (l+q) t (left t x)
    let C (x : ℝ) := remainderPair true false q l t (left t x)*pulse false (l+q) t (right t x)
    let D (x : ℝ) := remainderPair true false q l t (right t x)*pulse false (l+q) t (left t x)
    have hA : Integrable A := times_pulse (integral_shifted (integrable_remainderPair hl hu false false q l)
      (normShift t)) hl hu true _ (3-normShift t)
    have hB : Integrable B := times_pulse (integral_shifted (integrable_remainderPair hl hu false false q l)
      (3-normShift t)) hl hu true _ (normShift t)
    have hC : Integrable C := times_pulse (integral_shifted (integrable_remainderPair hl hu true false q l)
      (normShift t)) hl hu false _ (3-normShift t)
    have hD : Integrable D := times_pulse (integral_shifted (integrable_remainderPair hl hu true false q l)
      (3-normShift t)) hl hu false _ (normShift t)
    have hcopy := integrable_fourCopies ih.1 t
    have hStep : far (q+1) l t =ᵐ[volume] fun x => fourCopies t (far q l t) x +
        (A x+B x)+2*(C x+D x) := far_step hl hu q l
    have hAB : Integrable (fun x => A x+B x) := hA.add hB
    have hCD : Integrable (fun x => C x+D x) := hC.add hD
    have hABC : Integrable (fun x => fourCopies t (far q l t) x+(A x+B x)) := hcopy.add hAB
    refine ⟨(hABC.add (hCD.const_mul 2)).congr hStep.symm,?_⟩
    rw [integral_congr_ae hStep, integral_add hABC (hCD.const_mul 2),integral_add hcopy hAB,
      integral_fourCopies ih.1,integral_add hA hB,integral_const_mul,integral_add hC hD,
      show (∫ x, B x) = ∫ x, A x from reflected_cross false false true q l t,
      show (∫ x, D x) = ∫ x, C x from reflected_cross true false false q l t]
    dsimp only [A,C]
    rw [outer_by_inner hl hu,outer_by_inner hl hu,ih.2,Finset.sum_range_succ]
    simp only [Finset.sum_add_distrib]
    ring

end Favard.SignedTripleMain
