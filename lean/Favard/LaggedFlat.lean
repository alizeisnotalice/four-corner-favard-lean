import Favard.LaggedSpatial
import Favard.LaggedFlatData

/-! Deterministic two-sided spline estimates for the swapped flat law. -/
noncomputable section
open Set
namespace Favard.LaggedSpatial

def flatNumerator (u : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (flatWeight i j : ℝ) *
    g (4*x + transferStep i*u + transferStep j*(3-u))

def flatTransfer (u : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := flatNumerator u g x / 6

def flatProfile (w : ℤ → ℤ) (x : ℝ) : ℝ :=
  knotSpline (fun k => (w k : ℝ)) (320*x)

theorem flatProfile_even (w : ℤ → ℤ) (he : ∀ k, w (-k) = w k) (x : ℝ) :
    flatProfile w (-x) = flatProfile w x := by
  unfold flatProfile
  rw [mul_neg, knotSpline_even _ (fun k => by rw [he k])]

theorem flatNumerator_even (u : ℝ) (g : ℝ → ℝ) (he : ∀ x, g (-x) = g x) (x : ℝ) :
    flatNumerator u g (-x) = flatNumerator u g x := by
  have hstep (i : Fin 3) : transferStep i.rev = -transferStep i := by
    fin_cases i <;> norm_num [Fin.rev, transferStep]
  have hweight (i j : Fin 3) : flatWeight i.rev j.rev = flatWeight i j := by
    fin_cases i <;> fin_cases j <;> decide
  have hsum (f : Fin 3 → Fin 3 → ℝ) :
      (∑ i : Fin 3, ∑ j : Fin 3, f i.rev j.rev) = ∑ i : Fin 3, ∑ j : Fin 3, f i j := by
    simp only [Fin.sum_univ_three]
    rw [show (0:Fin 3).rev = 2 by decide, show (1:Fin 3).rev = 1 by decide,
      show (2:Fin 3).rev = 0 by decide]
    ac_rfl
  unfold flatNumerator
  rw [← hsum (fun i j => (flatWeight i j : ℝ) *
    g (4*(-x)+transferStep i*u+transferStep j*(3-u)))]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [hweight, hstep, hstep, show
    4*(-x)+(-transferStep i)*u+(-transferStep j)*(3-u) =
      -(4*x+transferStep i*u+transferStep j*(3-u)) by ring, he]

theorem integerGap_cast (s b : ℤ) (w : ℤ → ℤ) (U X : ℤ) :
    (integerGap s b w U X : ℝ) =
      48 * weightedGap 320 (fun k => (w k:ℝ)) (fun i j => s * (flatWeight i j:ℝ)) b U X := by
  have hs (y : ℤ) : (splineSample48 w (4*y):ℝ) =
      48*knotSpline (fun k => (w k:ℝ)) (y/12) := by
    rw [splineSample48_correct]
    push_cast
    congr 2
    ring
  have hsum (f : Fin 3 → Fin 3 → ℤ) : flatBandSum f = ∑ i : Fin 3, ∑ j : Fin 3, f i j := by
    simp only [flatBandSum, Fin.sum_univ_three]
    ac_rfl
  unfold integerGap weightedGap
  rw [hsum]
  change (((s * ∑ i : Fin 3, ∑ j : Fin 3,
    flatWeight i j * splineSample48 w (4*(X+gridNormal i j*U+gridOffset 320 j)) -
    b * splineSample48 w X):ℤ):ℝ) = _
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_sum, hs, splineSample48_correct]
  simp only [show ∀ a b : ℝ, a*(48*b) = 48*(a*b) by intros; ring, ← Finset.mul_sum]
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

theorem weightedGap_flat (s b : ℤ) (w : ℤ → ℤ) (u x : ℝ) :
    weightedGap 320 (fun k => (w k:ℝ)) (fun i j => s * (flatWeight i j:ℝ)) b
      (12*320*u) (48*320*x) =
      (s:ℝ) * flatNumerator u (flatProfile w) x - (b:ℝ) * flatProfile w x := by
  unfold weightedGap flatNumerator flatProfile
  rw [show 48*320*x/48 = 320*x by ring]
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [mul_assoc]
  congr 3
  simp only [gridNormal, gridOffset, transferStep]
  push_cast
  ring

theorem flat_of_integerGap (s b : ℤ) (w : ℤ → ℤ) (he : ∀ k, w (-k) = w k)
    (h : ∀ U X : ℤ, 2879 ≤ U → U ≤ 2881 → 0 ≤ X → X ≤ 15360 →
      splineIntVertex 2879 2881 U X → 0 ≤ integerGap s b w U X)
    {u x : ℝ} (hu : u ∈ Icc (2879/3840:ℝ) (2881/3840)) (hx : |x| ≤ 1) :
    (b:ℝ) * flatProfile w x ≤ (s:ℝ) * flatNumerator u (flatProfile w) x := by
  have hU : 12*320*u ∈ Icc ((2879:ℤ):ℝ) ((2881:ℤ):ℝ) := by
    push_cast; constructor <;> linarith [hu.1, hu.2]
  have hX : 48*320*|x| ∈ Icc (0:ℝ) (48*(320:ℕ)) :=
    ⟨by positivity, by push_cast; linarith⟩
  have hgap := weightedGap_of_vertices 320 (fun k => (w k:ℝ))
    (fun i j => s * (flatWeight i j:ℝ)) b 2879 2881
    (fun U X hU₁ hU₂ hX₁ hX₂ hv => by
      have hh := h U X hU₁ hU₂ hX₁ hX₂ ((splineVertex_iff_int ..).mp hv)
      apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 48)
      rw [← integerGap_cast]
      exact_mod_cast hh) hU hX
  rw [weightedGap_flat] at hgap
  have h₁ : flatProfile w |x| = flatProfile w x := by
    rcases le_total 0 x with hp|hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn, flatProfile_even w he]
  have h₂ : flatNumerator u (flatProfile w) |x| = flatNumerator u (flatProfile w) x := by
    rcases le_total 0 x with hp|hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn, flatNumerator_even _ _ (flatProfile_even w he)]
  rw [h₁, h₂] at hgap
  exact sub_nonneg.mp hgap

end Favard.LaggedSpatial
