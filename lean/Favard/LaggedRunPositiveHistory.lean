import Favard.LaggedRunPositiveCover
import Favard.LaggedEarlyMesh

/-! The covered early history and the positive moment give the selected ratio line. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

def laggedPositiveHistoryBad (n s r b : ℕ) (w h ρ : ℝ) (P : List ℝ) : Set ℝ :=
  {t ∈ laggedEarlyEvent n w s |
    Real.exp (((1-((s:ℝ)/1000000))/(r:ℝ))*w+(Real.log ρ/(r:ℝ))*b) < laggedRunR P h b t}

theorem laggedPositiveHistoryBad_bound {h C ρ K : ℝ} {r e : ℕ}
    (hr : 0 < r) (hm : laggedSpatialPositiveMoment h r C ρ) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hfifth : ∀ j : ℕ, (∫ t in Ioc laggedFirstGapLeft laggedFirstGapRight, exteriorT j t^5) ≤
      K*((j:ℝ)+1)^e*laggedHistoryRho^j) :
    ∃ A ≥ (0:ℝ), ∃ d : ℕ, ∀ (n s : ℕ) (w : ℝ), 0 < w →
      ∀ (P : List ℝ), 1 ≤ P.length → laggedEarlyPrefix n w ≤ P.length →
      (∀ h ∈ P, 0 ≤ h ∧ h ≤ 192) → ∀ b ≤ n,
      laggedFirstGapVolume.real (laggedPositiveHistoryBad n s r b w h ρ P) ≤ A*((n:ℝ)+1)^d*Real.exp (-w) := by
  obtain ⟨D,hD,d,hMoment⟩ := laggedRatioBinMoment_bound hr hm hρ.le laggedEarlyMeshWidth_pos laggedEarlyMeshWidth_le
  let B := 2049*(K*laggedHistoryRho^2*laggedEarlyThresholdFactor^5+(laggedFirstGapRight-laggedFirstGapLeft))
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg (by norm_num) (add_nonneg (by positivity) (by norm_num))
  refine ⟨14*D*B*2^e,by positivity,d+e,?_⟩
  intro n s w hw P hP₀ hj hP b hb
  let m := laggedEarlyPrefix n w
  let S := laggedEarlyMeshSelected n w s
  let a (i : Fin (4^m)) := laggedEarlyMeshStart+(i:ℝ)*laggedMeshWidth laggedEarlyMeshWidth m
  let c := laggedEarlyMeshWidth
  let Bn (i : Fin (4^m)) := laggedMeshBin (a i) c m 0
  let α := (s:ℝ)/1000000
  let T := Real.exp (((1-α)/(r:ℝ))*w+(Real.log ρ/(r:ℝ))*b)
  have he (i : Fin (4^m)) : Bn i = laggedEarlyMeshBin m i := by
    rw [laggedEarlyMeshBin_eq]
    unfold Bn a c laggedMeshBin
    simp only [Nat.cast_zero,zero_mul,add_zero,zero_add]
    congr 1
    ring
  have hstrip (i : Fin (4^m)) (_ : i ∈ S) : Bn i ⊆ laggedAngularWalls := by
    rw [he]
    intro z hz
    exact laggedEarlyMeshBin_walls i.isLt hz
  have hmass : (∑ i ∈ S, volume.real (Bn i)) ≤ B*((n:ℝ)+2)^e*Real.exp (-α*w) := by
    simp only [he]
    exact laggedEarlyMeshSelected_sum n hw s hK hfifth
  have hsub : laggedPositiveHistoryBad n s r b w h ρ P ⊆ laggedRatioBad P h b T (⋃ i ∈ S, Bn i) := by
    intro t ht
    refine ⟨ht.1.1,?_,ht.2⟩
    simp only [he]
    have hz : laggedAngle t = laggedAngularCoordinate t := by
      unfold laggedAngularCoordinate
      rw [laggedU_eq_angle]
      ring
    exact laggedEarlyMeshSelected_cover n w s ⟨t,ht.1,hz⟩
  have hcover := laggedRatioBad_measure_on_cover S a laggedEarlyMeshWidth_pos laggedEarlyMeshWidth_le
    hD hρ.le (show 0 < T by positivity) P hP b m hj hstrip (fun x hx => hMoment x P hP₀ hx b)
  change laggedFirstGapVolume.real (laggedRatioBad P h b T (⋃ i ∈ S, Bn i)) ≤
    (14*D*((b:ℝ)+1)^d*ρ^b/T^r)*∑ i ∈ S, volume.real (Bn i) at hcover
  have hcancel : 14*D*((b:ℝ)+1)^d*ρ^b/T^r = 14*D*((b:ℝ)+1)^d*Real.exp (-(1-α)*w) := by
    rw [show T^r = Real.exp ((1-α)*w)*ρ^b from laggedRatioThreshold_pow hr hρ,
      show -(1-α)*w = -((1-α)*w) by ring,Real.exp_neg]
    field_simp [pow_ne_zero b hρ.ne',Real.exp_ne_zero]
  have hequiv : -(1-α)*w + -α*w = -w := by ring
  have hbound : ((b:ℝ)+1)^d ≤ ((n:ℝ)+1)^d := by
    have hb' : (b:ℝ) ≤ n := Nat.cast_le.mpr hb
    exact pow_le_pow_left₀ (by positivity : 0 ≤ (b:ℝ)+1) (by linarith only [hb']) d
  have hbound' : ((n:ℝ)+2)^e ≤ 2^e*((n:ℝ)+1)^e := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith only [Nat.cast_nonneg (α:=ℝ) n]
  calc
    _ ≤ 14*D*((b:ℝ)+1)^d*Real.exp (-(1-α)*w)*(∑ i ∈ S, volume.real (Bn i)) := by
      apply (measureReal_mono hsub (measure_ne_top _ _)).trans
      rwa [hcancel] at hcover
    _ ≤ 14*D*((b:ℝ)+1)^d*Real.exp (-(1-α)*w)*(B*((n:ℝ)+2)^e*Real.exp (-α*w)) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = 14*D*B*((b:ℝ)+1)^d*((n:ℝ)+2)^e*Real.exp (-w) := by
      rw [← hequiv,Real.exp_add]
      ring
    _ ≤ (14*D*B*2^e)*((n:ℝ)+1)^(d+e)*Real.exp (-w) := by
      rw [pow_add]
      have hh := mul_le_mul hbound hbound' (by positivity : 0 ≤ ((n:ℝ)+2)^e)
        (by positivity : 0 ≤ ((n:ℝ)+1)^d)
      nlinarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ 14*D*B*Real.exp (-w) by positivity)]

end Favard
