import Favard.RefinedMomentPrefixSquare
import Favard.RefinedMomentKernelSum

/-! Polynomial off-center comparison and the actual linear spectral estimate. -/
noncomputable section
open MeasureTheory Set SchwartzMap
open scoped SchwartzMap
namespace Favard

private theorem angle_compare_depth (b : ℕ) {d : ℝ} (hd : d ≤ 1) :
    ∃ j ≤ b, d ≤ kernelScale j ∧ (j = b ∨ kernelScale (j+1) < d) := by
  induction b with
  | zero =>
    exact ⟨0,le_rfl,by simpa [kernelScale] using hd,Or.inl rfl⟩
  | succ b ih =>
    by_cases hh : d ≤ kernelScale (b+1)
    · exact ⟨b+1,le_rfl,hh,Or.inl rfl⟩
    · obtain ⟨j,hj,hj',hj''⟩ := ih
      exact ⟨j,hj.trans (by omega),hj',Or.inr (hj''.elim (fun h => h ▸ lt_of_not_ge hh) id)⟩

private theorem energyIncrement_growth_upper (j k : ℕ) {t : ℝ} (ha : 1/2 ≤ t) (hb : t ≤ 1) :
    energyIncrement (j+k) t ≤ (16:ℝ)^k*energyIncrement j t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc]
    exact (energyIncrement_compare (j+k) ha hb).2.trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))

/-- Coarse-scale comparison gives polynomial growth of the rate over the
reproducing-kernel scale. -/
theorem refinedTriangle_offCenter {a : ℝ} (ha : 1/3 < a) (ha' : a ≤ 1/2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ b m : ℕ, b ≤ m → m ≤ b+2 →
      ∀ {z w : ℝ}, z ∈ Icc a (1/2) → w ∈ Icc a (1/2) →
        triangleKernel b w ≤ C*(1+|(4:ℝ)^b*(w-z)|)^3*triangleKernel m z := by
  obtain ⟨U,hU,hNear⟩ := refinedTriangle_near ha ha'
  refine ⟨576*U,one_le_mul_of_one_le_of_one_le (by norm_num) hU,?_⟩
  intro b m hbm hmb z w hz hw
  have hdist : |w-z| ≤ 1 := abs_le.mpr ⟨by linarith [ha,hz.2,hw.1],by linarith [ha,hw.2,hz.1]⟩
  obtain ⟨j,hj,hij,hm⟩ := angle_compare_depth b hdist
  let a' := b-j
  let b' := m-j
  let x := 1+|(4:ℝ)^b*(w-z)|
  have hx : 1 ≤ x := by dsimp [x]; linarith only [abs_nonneg ((4:ℝ)^b*(w-z))]
  have hjm := hj.trans hbm
  have hw' := refinedSlope_band (ha.le.trans hw.1) hw.2
  have hz' := refinedSlope_band (ha.le.trans hz.1) hz.2
  have h₁ := energyIncrement_growth_upper j a' hw'.1 hw'.2
  have h₂ := hNear j hz.1 hz.2 hij
  have h₃ := energyIncrement_growth j b' hz'.1 hz'.2
  have hba : j+a'=b := by dsimp [a']; omega
  have hbb : j+b'=m := by dsimp [b']; omega
  rw [hba,refinedSlope_triangle (k := b) (ha.le.trans hw.1) hw.2,
    refinedSlope_triangle (k := j) (ha.le.trans hw.1) hw.2] at h₁
  rw [hbb,refinedSlope_triangle (k := j) (ha.le.trans hz.1) hz.2,
    refinedSlope_triangle (k := m) (ha.le.trans hz.1) hz.2] at h₃
  have h₃' : triangleKernel j z ≤ (3:ℝ)^b'*triangleKernel m z := by
    have h := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (3:ℝ)^b' by positivity)
    rwa [← mul_assoc,← mul_pow,show (3:ℝ)*(1/3)=1 by norm_num,one_pow,one_mul] at h
  have hD : 0 ≤ triangleKernel m z :=
    (mul_nonneg (show 0 ≤ (3*a-1)/2 by linarith) (show 0 ≤ (1/3:ℝ)^m by positivity)).trans
      (refinedTriangle_floor m ha hz.1 hz.2)
  have hN : (4:ℝ)^a' ≤ 4*x := by
    rcases hm with hm | hm
    · have he : a'=0 := by dsimp [a']; omega
      rw [he,pow_zero]
      linarith only [hx]
    · have h := mul_lt_mul_of_pos_left hm (show 0 < (4:ℝ)^(b+1) by positivity)
      have he : (4:ℝ)^(b+1)*kernelScale (j+1) = (4:ℝ)^a' := by
        rw [kernelScale,one_div,← hba]
        have hh : j+a'+1=a'+(j+1) := by omega
        rw [hh,pow_add,mul_assoc,← mul_pow,mul_inv_cancel₀ (by norm_num : (4:ℝ) ≠ 0),
          one_pow,mul_one]
      rw [he] at h
      apply h.le.trans
      dsimp only [x]
      rw [pow_succ,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (4:ℝ)^b)]
      linarith only [show (4:ℝ)^b*4*|w-z| = 4*((4:ℝ)^b*|w-z|) by ring]
  have hU₀ := zero_le_one.trans hU
  have hP : (3:ℝ)^b' ≤ 9*(3:ℝ)^a' := by
    have hba' : b' ≤ a'+2 := by dsimp [a',b']; omega
    calc
      _ ≤ (3:ℝ)^(a'+2) := pow_le_pow_right₀ (by norm_num) hba'
      _ = _ := by rw [pow_add]; ring
  have hPow : (48:ℝ)^a' ≤ 64*x^3 := by
    calc
      _ ≤ (64:ℝ)^a' := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = ((4:ℝ)^a')^3 := by
        rw [show (64:ℝ)=4^3 by norm_num,pow_right_comm (4:ℝ) 3 a']
      _ ≤ (4*x)^3 := pow_le_pow_left₀ (by positivity) hN 3
      _ = _ := by ring
  calc
    _ ≤ (16:ℝ)^a'*triangleKernel j w := h₁
    _ ≤ (16:ℝ)^a'*(U*triangleKernel j z) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ ≤ (16:ℝ)^a'*(U*((3:ℝ)^b'*triangleKernel m z)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃' hU₀) (by positivity)
    _ ≤ (16:ℝ)^a'*(U*(9*(3:ℝ)^a'*triangleKernel m z)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP hD) hU₀) (by positivity)
    _ = (9*U*triangleKernel m z)*(48:ℝ)^a' := by
      rw [show (48:ℝ)=16*3 by norm_num,mul_pow]
      ring
    _ ≤ (9*U*triangleKernel m z)*(64*x^3) := mul_le_mul_of_nonneg_left hPow (by positivity)
    _ = _ := by dsimp only [x]; ring

/-- The linear spectral term in Eq. (4), with the concrete kernel and all
finite-depth remainders absorbed into the original positive rate. -/
theorem refinedChosenLinearSpectrum {a : ℝ} (ha : 1/3 < a) (ha' : a ≤ 1/2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ b : ℕ, ∀ {z : ℝ}, z ∈ Icc a (1/2) →
      refinedChosenSpectralMoment b 1 (refinedSlope z) ≤ C*triangleKernel b z := by
  obtain ⟨U,hU,hRate⟩ := refinedAngularRate_comparable ha
  let δ := 3*a-1
  let M := ‖refinedChosenSpectrum.toBoundedContinuousFunction‖
  let S := SchwartzMap.seminorm ℝ 2 0 refinedChosenProfile
  let B := (5/2:ℝ)*(S/δ^2)
  let C := max 1 (M*(2*U+2*B/δ))
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδ₀ : δ ≤ 1/2 := by dsimp [δ]; linarith
  have hS : 0 ≤ S := apply_nonneg _ _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hM : 0 ≤ M := norm_nonneg _
  refine ⟨C,le_max_left _ _,?_⟩
  intro b z hz
  have ht := (by norm_num : (0:ℝ) ≤ 1/2).trans (refinedSlope_band (ha.le.trans hz.1) hz.2).1
  have hu₁ : 1+δ ≤ normShift (refinedSlope z) := by
    rw [refinedSlope_shift (by linarith [hz.2])]
    dsimp [δ]; linarith [hz.1]
  have hu₂ : 1+δ ≤ 3-normShift (refinedSlope z) := by
    rw [refinedSlope_shift (by linarith [hz.2])]
    linarith [hz.2]
  have h := refinedChosenProfile_square_bound b 2 ht hδ hu₁ hu₂
  have he : (5/2:ℝ)*((4:ℝ)^b*(S*((4:ℝ)^b*δ)^(-(2:ℕ):ℝ))) = B*(1/4:ℝ)^b := by
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast,mul_pow,one_div,inv_pow,← inv_pow]
    dsimp [B]
    field_simp
    have hPow : (4:ℝ)^b*(1/4:ℝ)^b = 1 := by rw [← mul_pow]; norm_num
    calc
      S = S*1 := by ring
      _ = S*((4:ℝ)^b*(1/4:ℝ)^b) := by rw [hPow]
      _ = _ := by ring
  have hr : 0 ≤ triangleKernel b z := (by positivity : 0 ≤ δ/2*(1/3:ℝ)^b).trans
    (refinedTriangle_floor b ha hz.1 hz.2)
  have hf : (1/4:ℝ)^b ≤ (2/δ)*triangleKernel b z := by
    have h := mul_le_mul_of_nonneg_left (refinedTriangle_floor b ha hz.1 hz.2)
      (show 0 ≤ 2/δ by positivity)
    change 2/δ*(δ/2*(1/3:ℝ)^b) ≤ _ at h
    rw [show 2/δ*(δ/2*(1/3:ℝ)^b)=(1/3:ℝ)^b by field_simp] at h
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num) b).trans h
  simp only [refinedChosenSpectralMoment,Real.rpow_one]
  dsimp only at h
  change _ ≤ M*(2*refinedAngularRate b z+_) at h
  rw [he] at h
  calc
    _ ≤ M*(2*refinedAngularRate b z+B*(1/4:ℝ)^b) := h
    _ ≤ M*(2*(U*triangleKernel b z)+B*((2/δ)*triangleKernel b z)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hRate b hz.1 hz.2).2
        (by norm_num)) (mul_le_mul_of_nonneg_left hf hB)) hM
    _ = (M*(2*U+2*B/δ))*triangleKernel b z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hr

end Favard
