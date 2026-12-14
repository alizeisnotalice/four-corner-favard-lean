import Favard.TriplePatterns

/-! Identification of the aggregate native two-split chart with the finite
binary-coordinate patterns of the exact residual integral. -/
noncomputable section
open MeasureTheory Set
namespace Favard.TriplePatterns
open TripleGeometry

abbrev Corners (n : ℕ) := Bits n × Bits n

private def splitCorner (n : ℕ) : (Bit × Bit) × Corners n ≃ Corners (n+1) where
  toFun p := (List.Vector.cons p.1.1 p.2.1,List.Vector.cons p.1.2 p.2.2)
  invFun p := ((p.1.head,p.2.head),(p.1.tail,p.2.tail))
  left_inv := by rintro ⟨⟨a,b⟩,c,d⟩; simp
  right_inv := by rintro ⟨a,b⟩; simp

private def step (z : ℝ) (c : Bit × Bit) (x : ℝ) :=
  4*x-3*((1-z)*(c.1.val:ℝ)+z*(1-(c.2.val:ℝ)))

private def wordArg {n : ℕ} (z : ℝ) (p : Corners n) (x : ℝ) :=
  (x-project (1-kernelScale n) z (bitValue p.1.val) (bitValue p.2.val))/kernelScale n

private theorem word_cons {n : ℕ} (z x : ℝ) (c : Bit × Bit) (p : Corners n) :
    wordArg z (splitCorner n (c,p)) x = wordArg z p (step z c x) := by
  dsimp [wordArg,splitCorner]
  rw [List.Vector.cons_val,List.Vector.cons_val]
  simp only [bitValue,kernelScale_succ,project,step]
  field_simp [(kernelScale_pos n).ne']
  ring

private def liftCopies : ℕ → ℝ → (ℝ → ℝ) → ℝ → ℝ
  | 0, _, f => f
  | j+1, t, f => fourCopies t (liftCopies j t f)

private theorem four_as_sum {z t : ℝ} (h : normShift t=3*z) (x : ℝ) (F : ℝ → ℝ) :
    fourCopies t F x = ∑ c : Bit × Bit, F (step z c x) := by
  simp only [Fintype.sum_prod_type,Bit,Fin.sum_univ_two]
  unfold fourCopies step
  norm_num [h]
  ring_nf

private theorem lift_as_sum (n : ℕ) {z t : ℝ} (h : normShift t=3*z) (F : ℝ → ℝ) (x : ℝ) :
    liftCopies n t F x = ∑ p : Corners n, F (wordArg z p x) := by
  induction n generalizing x with
  | zero =>
    have hh (p : Corners 0) : wordArg z p x=x := by
      obtain ⟨a,b⟩ := p
      obtain ⟨a,ha⟩ := a
      obtain ⟨b,hb⟩ := b
      have ea := List.length_eq_zero_iff.mp ha
      have eb := List.length_eq_zero_iff.mp hb
      subst a; subst b
      simp [wordArg,kernelScale,bitValue,project]
    simp [liftCopies,hh,Corners,Bits,card_vector,Bit]
  | succ n ih =>
    change fourCopies t (liftCopies n t F) x = _
    rw [four_as_sum h,← (splitCorner n).sum_comp (fun p => F (wordArg z p x))]
    simp only [Fintype.sum_prod_type,word_cons,ih]

private def unitTest (u : ℝ) : ℝ := (Icc (0:ℝ) 1).indicator (fun _ => 1) u

private theorem Z_as_sum (n : ℕ) {z t : ℝ} (h : normShift t=3*z) (x : ℝ) :
    Z n t x = ∑ w : Corners n, unitTest (wordArg z w x) := by
  have hh (k : ℕ) : Z k t = liftCopies k t unitTest := by
    induction k with
    | zero => rfl
    | succ k ih => change fourCopies t (Z k t) = _; rw [ih]; rfl
  rw [hh,lift_as_sum n h]

private theorem pairChart_as_sum (j s : ℕ) {z t : ℝ} (h : normShift t=3*z) (x : ℝ) :
    pairChart j s t x =
      ∑ p : Corners j, Z s t (left t (wordArg z p x))*Z s t (right t (wordArg z p x)) := by
  have hh : pairChart j s t = liftCopies j t (fun u => Z s t (left t u)*Z s t (right t u)) := by
    induction j with
    | zero => rfl
    | succ j ih => change fourCopies t (pairChart j s t) = _; rw [ih]; rfl
  rw [hh,lift_as_sum j h]

private abbrev Quad (j s : ℕ) := Corners j × Corners s × Corners s × Corners (j+1+s)

private def patternEquiv (j s : ℕ) : Quad j s ≃ Pattern j s where
  toFun a := ((a.1.1,a.2.1.1,a.2.2.1.1,a.2.2.2.1),(a.1.2,a.2.1.2,a.2.2.1.2,a.2.2.2.2))
  invFun w := ((w.1.1,w.2.1),(w.1.2.1,w.2.2.1),(w.1.2.2.1,w.2.2.2.1),(w.1.2.2.2,w.2.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem coords {j s : ℕ} (a : Quad j s) (z x : ℝ) :
    let w := patternEquiv j s a
    let g := kernelScale (j+1)
    let q := kernelScale s
    let X := digitAxis w.1
    let Y := digitAxis w.2
    let L := 1-width g q
    wordArg z a.2.1 (step z (0,0) (wordArg z a.1 (step z (0,0) x))) =
      (extreme g q L X Y (z,x)).1 ∧
    wordArg z a.2.2.1 (step z (1,1) (wordArg z a.1 (step z (0,0) x))) =
      TripleGeometry.residual (width g q) x (project L z (X.second g) (Y.second g)) ∧
    wordArg z a.2.2.2 (step z (1,1) x) = (extreme g q L X Y (z,x)).2 := by
  have hs : kernelScale (j+1+s) = kernelScale (j+1)*kernelScale s := by simp [kernelScale,pow_add]
  dsimp [wordArg,step,extreme,TripleGeometry.residual,project,Axis.first,Axis.second,Axis.third,
    digitAxis,patternEquiv,width]
  rw [hs,kernelScale_succ]
  norm_num
  refine ⟨?_,?_,?_⟩ <;> field_simp [(kernelScale_pos j).ne',(kernelScale_pos s).ne'] <;> ring

private theorem expand_four {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → ℝ) (g : A → C → ℝ) (h : D → ℝ) :
    (∑ a, (∑ b, f a b)*(∑ c, g a c))*(∑ d, h d) =
      ∑ a, ∑ b, ∑ c, ∑ d, f a b*g a c*h d := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum Finset.univ (g a) (f a b),Finset.sum_mul]
  exact Finset.sum_congr rfl (fun c _ => Finset.mul_sum ..)

/-- The residual test of three closed projected word hulls. -/
def indicatorTest (a : ℝ × ℝ × ℝ × ℝ) := unitTest a.2.1*unitTest a.2.2.1*unitTest a.2.2.2

theorem chart_eq_digit_sum (j s : ℕ) {t z : ℝ} (h : normShift t=3*z) (x : ℝ) :
    chart j s t x = ∑ w : Pattern j s, patternTest w indicatorTest (z,x) := by
  let term (a : Quad j s) :=
    unitTest (wordArg z a.2.1 (step z (0,0) (wordArg z a.1 (step z (0,0) x)))) *
    unitTest (wordArg z a.2.2.1 (step z (1,1) (wordArg z a.1 (step z (0,0) x)))) *
    unitTest (wordArg z a.2.2.2 (step z (1,1) x))
  have he (a : Quad j s) : term a = patternTest (patternEquiv j s a) indicatorTest (z,x) := by
    obtain ⟨h1,h2,h3⟩ := coords a z x
    unfold term
    rw [h1,h2,h3]
    rfl
  have hl (y : ℝ) : left t y = step z (0,0) y := by norm_num [left,step,h]
  have hr (y : ℝ) : right t y = step z (1,1) y := by norm_num [right,step,h]; ring
  trans ∑ a : Quad j s, term a
  · unfold chart
    rw [pairChart_as_sum j s h]
    simp_rw [Z_as_sum _ h,hl,hr]
    rw [expand_four]
    simp only [Quad,Fintype.sum_prod_type,term]
  · exact Fintype.sum_equiv (patternEquiv j s) _ _ he

theorem measurable_indicatorTest : Measurable indicatorTest := by
  have hm : Measurable unitTest := measurable_const.indicator measurableSet_Icc
  unfold indicatorTest
  fun_prop

theorem indicatorTest_cases (a : ℝ × ℝ × ℝ × ℝ) : indicatorTest a=0 ∨ indicatorTest a=1 := by
  unfold indicatorTest unitTest
  simp only [Set.indicator]
  split_ifs <;> norm_num

theorem indicatorTest_support (z a b c : ℝ) (h : (a,c) ∉ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :
    indicatorTest (z,a,b,c)=0 := by
  unfold indicatorTest unitTest
  by_cases ha : a ∈ Icc (0:ℝ) 1
  · have hc : c ∉ Icc (0:ℝ) 1 := fun hh => h ⟨ha,hh⟩
    simp [hc]
  · simp [ha]

end Favard.TriplePatterns
