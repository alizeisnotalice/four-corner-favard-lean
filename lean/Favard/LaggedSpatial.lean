import Favard.SplineGrid
import Favard.LaggedInverseData

/-! Weighted spline inequality on a real rectangle using the same grid walls as
the original spatial growth test. The coefficients may have either sign. -/
noncomputable section
open Set Filter Topology
namespace Favard.LaggedSpatial

def weightedGap (n : ℕ) (w : ℤ → ℝ) (a : Fin 3 → Fin 3 → ℝ) (b : ℝ) (U X : ℝ) : ℝ :=
  (∑ i : Fin 3, ∑ j : Fin 3, a i j *
    knotSpline w ((X + gridNormal i j*U + gridOffset n j)/12)) - b*knotSpline w (X/48)

private theorem knotSpline_cell_at (w : ℤ → ℝ) (k : ℤ) {x : ℝ}
    (hx : x ∈ Icc (k:ℝ) ((k:ℝ)+1)) :
    knotSpline w x = (1-(x-k))*w k + (x-k)*w (k+1) := by
  convert knotSpline_cell w k (t := x-k) ⟨by linarith [hx.1], by linarith [hx.2]⟩ using 2
  ring

private theorem wall_vertex_integer (a b : ℤ) {U X : ℝ} (h : splineVertex a b U X) :
    ∃ x u : ℤ, X = x ∧ U = u := by
  rcases h with ⟨he,c,_,_,k,hk⟩ | ⟨c,d,hcd,hl,hd⟩
  · rcases he with rfl|rfl
    · refine ⟨12*k-c*a,a,?_,rfl⟩
      push_cast; linarith only [hk]
    · refine ⟨12*k-c*b,b,?_,rfl⟩
      push_cast; linarith only [hk]
  · obtain ⟨k,hk⟩ := hl.2.2
    obtain ⟨j,hj⟩ := hd.2.2
    exact spline_break_intersection hl.1 hd.2.1 hcd hk hj

private theorem small_segment_Ioo {a b x : ℝ} (hx : x ∈ Ioo a b) (d : ℝ) :
    ∀ᶠ h : ℝ in 𝓝 0, x+h*d ∈ Ioo a b ∧ x-h*d ∈ Ioo a b := by
  have hp : Continuous (fun h : ℝ => x+h*d) := by fun_prop
  have hm : Continuous (fun h : ℝ => x-h*d) := by fun_prop
  have h₁ := hp.continuousAt (x := 0) (Ioo_mem_nhds (by simpa using hx.1) (by simpa using hx.2))
  have h₂ := hm.continuousAt (x := 0) (Ioo_mem_nhds (by simpa using hx.1) (by simpa using hx.2))
  exact Filter.Eventually.and h₁ h₂

private theorem small_segment_Icc {a b x d : ℝ} (hx : x ∈ Icc a b)
    (hc : x=a ∨ x=b → d=0) :
    ∀ᶠ h : ℝ in 𝓝 0, x+h*d ∈ Icc a b ∧ x-h*d ∈ Icc a b := by
  by_cases he : x=a ∨ x=b
  · rw [hc he]; exact Eventually.of_forall (by simpa using And.intro hx hx)
  have ho : x ∈ Ioo a b := ⟨lt_of_le_of_ne hx.1 (fun h => he (Or.inl h.symm)),
    lt_of_le_of_ne hx.2 (fun h => he (Or.inr h))⟩
  filter_upwards [small_segment_Ioo ho d] with h hh
  exact ⟨Ioo_subset_Icc_self hh.1, Ioo_subset_Icc_self hh.2⟩

private theorem knotSpline_midpoint_local (w : ℤ → ℝ) (y e : ℝ)
    (h : ∀ k : ℤ, y = k → e=0) :
    ∀ᶠ s : ℝ in 𝓝 0, knotSpline w (y+s*e) + knotSpline w (y-s*e) = 2*knotSpline w y := by
  let k := ⌊y⌋
  have hy : y ∈ Icc (k:ℝ) ((k:ℝ)+1) := ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩
  have hh : y = k ∨ y = (k:ℝ)+1 → e=0 := by
    rintro (h₁|h₂)
    · exact h k h₁
    · exact h (k+1) (by simpa using h₂)
  filter_upwards [small_segment_Icc hy hh] with s hs
  rw [knotSpline_cell_at w k hs.1, knotSpline_cell_at w k hs.2, knotSpline_cell_at w k hy]
  ring

private theorem weightedGap_midpoint_local (n : ℕ) (w : ℤ → ℝ) (a : Fin 3 → Fin 3 → ℝ) (b : ℝ) (U X du dx : ℝ)
    (hwall : ∀ c : ℤ, onSplineWall U X c → dx+c*du=0) :
    ∀ᶠ s : ℝ in 𝓝 0, weightedGap n w a b (U+s*du) (X+s*dx) +
      weightedGap n w a b (U-s*du) (X-s*dx) = 2*weightedGap n w a b U X := by
  let A (i j : Fin 3) (u x : ℝ) := (x+gridNormal i j*u+gridOffset n j)/12
  have hcomp (i j : Fin 3) : ∀ᶠ s : ℝ in 𝓝 0,
      knotSpline w (A i j (U+s*du) (X+s*dx)) + knotSpline w (A i j (U-s*du) (X-s*dx)) =
        2*knotSpline w (A i j U X) := by
    let c := gridNormal i j
    have hnorm : -2 ≤ c ∧ c ≤ 2 := by dsimp [c,gridNormal]; omega
    have hh := knotSpline_midpoint_local w (A i j U X) ((dx+c*du)/12) (by
      intro k hk
      have ho : onSplineWall U X c := ⟨hnorm.1,hnorm.2, k-3*n*((j.val:ℤ)-1), by
        dsimp only [A,gridOffset] at hk
        push_cast at hk ⊢
        dsimp only [c]; linarith only [hk]⟩
      rw [hwall c ho,zero_div])
    filter_upwards [hh] with s hs
    convert hs using 2 <;> congr 1 <;> dsimp only [A,c] <;> ring
  have hbase := knotSpline_midpoint_local w (X/48) (dx/48) (by
    intro k hk
    have hw : onSplineWall U X 0 := ⟨by decide,by decide,4*k,by push_cast; linarith only [hk]⟩
    have hd : dx=0 := by simpa using hwall 0 hw
    rw [hd,zero_div])
  have hall := Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hcomp i))
  filter_upwards [hbase,hall] with s hb hs
  have hsum := congrArg (fun f : Fin 3 → Fin 3 → ℝ => ∑ i, ∑ j, a i j*f i j)
    (funext (fun i => funext (hs i)))
  simp only [mul_add, Finset.sum_add_distrib,
    show ∀ d f : ℝ, d*(2*f) = 2*(d*f) by intros; ring, ← Finset.mul_sum] at hsum
  unfold weightedGap
  rw [show (X+s*dx)/48 = X/48+s*(dx/48) by ring, show (X-s*dx)/48 = X/48-s*(dx/48) by ring]
  dsimp only [A] at hsum
  linarith only [congrArg (fun x : ℝ => b*x) hb, hsum]

private theorem admissible_direction (n : ℕ) {a b U X : ℝ} (hv : ¬ splineVertex a b U X) :
    ∃ du dx : ℝ, (du ≠ 0 ∨ dx ≠ 0) ∧ (U=a ∨ U=b → du=0) ∧
      (X=0 ∨ X=48*n → dx=0) ∧ (∀ c, onSplineWall U X c → dx+c*du=0) := by
  have hxwall (h : X=0 ∨ X=48*n) : onSplineWall U X 0 := by
    refine ⟨by decide,by decide,?_⟩
    rcases h with rfl | rfl
    · exact ⟨0,by norm_num⟩
    · exact ⟨4*n, by push_cast; ring⟩
  by_cases he : U=a ∨ U=b
  · have hnone (c : ℤ) (h : onSplineWall U X c) : False := hv (Or.inl ⟨he,c,h⟩)
    exact ⟨0,1,Or.inr one_ne_zero,fun _ => rfl,fun hx => (hnone _ (hxwall hx)).elim,
      fun c hw => (hnone c hw).elim⟩
  by_cases hex : ∃ c, onSplineWall U X c
  · obtain ⟨c,hc⟩ := hex
    have hu (d : ℤ) (hd : onSplineWall U X d) : d=c := by
      rcases lt_trichotomy d c with h|h|h
      · exact (hv (Or.inr ⟨d,c,h,hd,hc⟩)).elim
      · exact h
      · exact (hv (Or.inr ⟨c,d,h,hc,hd⟩)).elim
    refine ⟨1,-(c:ℝ),Or.inl one_ne_zero,fun h => (he h).elim,?_,?_⟩
    · intro hx; rw [← hu 0 (hxwall hx)]; norm_num
    · intro d hd; rw [hu d hd]; ring
  · exact ⟨1,0,Or.inl one_ne_zero,fun h => (he h).elim,fun _ => rfl,fun c h => (hex ⟨c,h⟩).elim⟩

set_option maxHeartbeats 1800000 in
/-- The sparse replay criterion on the full real parameter rectangle. On an
end wall it suffices to test one normal; in the interior two distinct normals
are required. All tested arguments are integer grid coordinates. -/
theorem weightedGap_of_vertices (n : ℕ) (w : ℤ → ℝ) (s : Fin 3 → Fin 3 → ℝ) (c : ℝ) (a b : ℤ)
    (check : ∀ u x : ℤ, a ≤ u → u ≤ b → 0 ≤ x → x ≤ 48*n →
      splineVertex a b u x → 0 ≤ weightedGap n w s c u x)
    {U X : ℝ} (hU : U ∈ Icc (a:ℝ) (b:ℝ)) (hX : X ∈ Icc 0 (48*(n:ℝ))) :
    0 ≤ weightedGap n w s c U X := by
  let S : Set (ℝ × ℝ) := Icc (a:ℝ) (b:ℝ) ×ˢ Icc 0 (48*(n:ℝ))
  let F (p : ℝ × ℝ) := weightedGap n w s c p.1 p.2
  let Q (p : ℝ × ℝ) := p.1^2+p.2^2
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hF : Continuous F := by
    unfold F weightedGap
    fun_prop (disch := exact continuous_knotSpline _)
  have hQ : Continuous Q := by unfold Q; fun_prop
  have hin : (U,X) ∈ S := ⟨hU,hX⟩
  obtain ⟨p,hp,hpmin⟩ := hS.exists_isMinOn ⟨_,hin⟩ hF.continuousOn
  let M := S ∩ {q | F q = F p}
  have hM : IsCompact M := hS.inter_right (isClosed_eq hF continuous_const)
  have hpM : p ∈ M := ⟨hp,rfl⟩
  obtain ⟨q,hq,hqmax⟩ := hM.exists_isMaxOn ⟨p,hpM⟩ hQ.continuousOn
  have hv : splineVertex a b q.1 q.2 := by
    by_contra hnot
    obtain ⟨du,dx,hne,hu,hx,hwall⟩ := admissible_direction n hnot
    have hseg := weightedGap_midpoint_local n w s c q.1 q.2 du dx hwall
    have hu' := small_segment_Icc hq.1.1 hu
    have hx' := small_segment_Icc hq.1.2 hx
    obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp ((hseg.and hu').and hx')
    let s := ε/2
    have hs : 0 < s := by dsimp [s]; linarith
    have hsmall : dist s 0 < ε := by rw [Real.dist_eq,sub_zero,abs_of_pos hs]; dsimp [s]; linarith
    obtain ⟨⟨hmid,hU'⟩,hX'⟩ := hh hsmall
    let v : ℝ × ℝ := (q.1+s*du,q.2+s*dx)
    let v' : ℝ × ℝ := (q.1-s*du,q.2-s*dx)
    have hvS : v ∈ S := ⟨hU'.1,hX'.1⟩
    have hv'S : v' ∈ S := ⟨hU'.2,hX'.2⟩
    change F v + F v' = 2*F q at hmid
    have hqF : F q = F p := hq.2
    have hmin₁ : F p ≤ F v := hpmin hvS
    have hmin₂ : F p ≤ F v' := hpmin hv'S
    have hvF : F v = F p := by linarith only [hmin₁,hmin₂,hmid,hqF]
    have hv'F : F v' = F p := by linarith only [hmin₁,hmin₂,hmid,hqF]
    have hmax₁ : Q v ≤ Q q := hqmax (show v ∈ M from ⟨hvS,hvF⟩)
    have hmax₂ : Q v' ≤ Q q := hqmax (show v' ∈ M from ⟨hv'S,hv'F⟩)
    have hpos : 0 < (s*du)^2 + (s*dx)^2 := by
      rcases hne with hd|hd
      · positivity [sq_pos_of_ne_zero (mul_ne_zero hs.ne' hd)]
      · positivity [sq_pos_of_ne_zero (mul_ne_zero hs.ne' hd)]
    dsimp only [Q,v,v'] at hmax₁ hmax₂
    nlinarith only [hmax₁,hmax₂,hpos]
  obtain ⟨x,u,heX,heU⟩ := wall_vertex_integer a b hv
  have h₁ := hq.1.1
  have h₂ := hq.1.2
  change q.1 ∈ Icc (a:ℝ) b at h₁
  change q.2 ∈ Icc (0:ℝ) (48*(n:ℝ)) at h₂
  rw [heU] at h₁; rw [heX] at h₂; rw [heU,heX] at hv
  have hcheck := check u x (by exact_mod_cast h₁.1) (by exact_mod_cast h₁.2)
    (by exact_mod_cast h₂.1) (by exact_mod_cast h₂.2) hv
  have hq0 : 0 ≤ F q := by dsimp only [F]; rwa [heU,heX]
  have hval : F q = F p := hq.2
  have hlast : F p ≤ F (U,X) := hpmin hin
  change 0 ≤ F (U,X)
  exact hq0.trans (hval.trans_le hlast)

end Favard.LaggedSpatial
