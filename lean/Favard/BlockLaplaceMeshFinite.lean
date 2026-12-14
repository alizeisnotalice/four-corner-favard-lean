import Favard.BlockLaplaceMeshMoments

/-! The finite geometric estimate on the actual logarithmic partition. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

set_option maxHeartbeats 750000 in
/-- The first block uses mass conservation. A single later-block majorant also
covers the final shorter or empty block. -/
theorem logarithmicLaplaceMesh_finite_moment_budget :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (A a θ η ρ κ δ R : ℝ),
      let L := logarithmicBlockLength n
      let d := delayDepth n
      let B := logarithmicLaplaceBlockMesh n
      let Q := 2*A/((n:ℝ)*a)
      let q := ((n:ℝ)^4)⁻¹
      let M := blockLaplaceCommonStepBudget L a Q q δ θ η ρ κ
        (C*(d:ℝ)*a^2) (C*(L:ℝ)*a^2) (C*(n:ℝ)*a^2) (C*(L:ℝ)*((n:ℝ)+1)*δ)
        (R*a^2) (1900000000*(L:ℝ)*a^3)
      2 ≤ n → 2*d ≤ L → L ≤ n → (1+A)/A ≤ (n:ℝ)^3 →
      0 < A → 0 < a → a ≤ 1/8 → 1 ≤ (n:ℝ)*a →
      0 < θ → 0 < η → 0 < ρ → 0 < κ → ((4:ℝ)^d)⁻¹ ≤ δ → localScaleDecay d ≤ δ →
      0 ≤ R → (∫ t in (1/2+a)..(1/2+2*a), |limitingRate t-tilt t|) ≤ R*a^2 →
      blockShellBound n a (B.delayedError (logarithmicLaplaceLag n a) A Q)
        ((n:ℝ)*(Q^2/2*(1572*(L:ℝ)*a^2)+((n:ℝ)/(L:ℝ))*M)) ∧
      blockShellBound n a (B.energySum Q) (4*A^2*C) := by
  obtain ⟨C₀,hC₀,hS₀⟩ := blockLocalError_integral
  let C : ℝ := max C₀ 3800000008
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  have hC' : (3800000008:ℝ) ≤ C := le_max_right _ _
  have hC₀C : C₀ ≤ C := le_max_left _ _
  have hCw : (1900000004:ℝ) ≤ C := by linarith
  have hCe : (1569:ℝ) ≤ C := by linarith
  refine ⟨C,hC,?_⟩
  intro n A a θ η ρ κ δ R L d B Q q M hn hdL hLn hnA hA ha ha' hna hθ hη hρ hκ hδ hdec hR hrate
  have hn₁ : 0 < n := by omega
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn₁
  have ha₁ : a ≤ 1/4 := by linarith
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hd : 16 ≤ d := delayDepth_large hn
  have hL : 0 < L := by omega
  have hL₀ : (0:ℝ) < L := by exact_mod_cast hL
  have hδ₀ : 0 ≤ δ := (show 0 ≤ ((4:ℝ)^d)⁻¹ by positivity).trans hδ
  have hLmax : max 1 (logarithmicBlockLength n) = L := max_eq_right (by omega)
  have hcount : B.count = n/L+1 := by
    change n/(max 1 (logarithmicBlockLength n))+1 = _
    rw [hLmax]
  have hcut i : B.cut i = min (i*L) n := by
    change min (i*(max 1 (logarithmicBlockLength n))) n = _
    rw [hLmax]
  have hcut0 : B.cut 0 = 0 := B.start_eq
  have hcut1 : B.cut 1 = L := by rw [hcut,one_mul,min_eq_left hLn]
  have hwidth i : B.cut (i+1)-B.cut i ≤ L := by
    simpa only [hLmax] using logarithmicLaplaceBlockMesh_width_le n i
  have hB (i : ℕ) : B.cut i ≤ n := by rw [hcut]; exact min_le_right _ _
  have hM : 0 ≤ M := by dsimp [M, blockLaplaceCommonStepBudget,q]; positivity
  let e i := if i=0 then Q^2/2*(1572*(L:ℝ)*a^2) else M
  have hStep (i : ℕ) :
      let u := B.cut i
      let v := B.cut (i+1)
      let f := fun t => blockParameter n v A (tilt t)
      blockShellBound 1 a (fun t => Q*|blockLinear u v t (f t)|+
        Q^2/2*|blockDelayedSquare (logarithmicLaplaceLag n a i) u v t (f t)-
          2*((v:ℝ)-(u:ℝ))*tilt t*blockGFirst u t (f t)|+
        Q^2*blockJumpSquare u (logarithmicLaplaceLag n a i) t) (e i) := by
    intro u v f
    have hf (t : ℝ) (ht : t ∈ Icc (1/2+a) (1/2+2*a)) : ((n:ℝ)^4)⁻¹ ≤ f t ∧ f t ≤ Q :=
      blockParameter_shell_bounds hn₁ (hB (i+1)) hA ha ha₁ hnA ht
    by_cases hi : i=0
    · subst i
      have hlag : logarithmicLaplaceLag n a 0 = 0 := by
        change B.cut 0-2*d = 0
        rw [hcut0,Nat.zero_sub]
      dsimp only [u,v,e]
      rw [ite_eq_left rfl,hcut0,hcut1,hlag,Nat.cast_zero,sub_zero]
      exact blockLaplace_first_step_shell_bound L ha ha₁ _ (fun t ht =>
        (show 0 ≤ ((n:ℝ)^4)⁻¹ by positivity).trans ((hf t ht).1))
    · let l := v-u
      have hu : u ≤ v := B.mono (Nat.le_succ i)
      have huv : u+l=v := Nat.add_sub_of_le hu
      have hl : l ≤ L := hwidth i
      have hl' : (l:ℝ) ≤ L := by exact_mod_cast hl
      have hdU : 2*d ≤ u := hdL.trans (by
        dsimp only [u]
        rw [hcut]
        have hi₁ : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi
        exact le_min (by simpa only [one_mul] using Nat.mul_le_mul_right L hi₁) hLn)
      have hlag : logarithmicLaplaceLag n a i = u-2*d := rfl
      have hW : (∫ t in (1/2+a)..(1/2+2*a), blockJumpSquare (u+l) u t) ≤ C*(L:ℝ)*a^2 :=
        (blockLaplace_ordinary_step_shell_upper u l ha ha').trans (by gcongr)
      have hD : (∫ t in (1/2+a)..(1/2+2*a), blockJumpSquare u (u-2*d) t) ≤ C*(d:ℝ)*a^2 := by
        have h := blockLaplace_ordinary_step_shell_upper (u-2*d) (2*d) ha ha'
        rw [Nat.sub_add_cancel hdU] at h
        push_cast at h
        exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_right hC' (show 0 ≤ (d:ℝ)*a^2 by positivity)])
      have hE (j : ℕ) (hj : j ≤ n) : (∫ t in (1/2+a)..(1/2+2*a), energy j t) ≤ C*(n:ℝ)*a^2 :=
        (blockLaplace_energy_shell_upper j n hj ha ha₁ hna).trans (by gcongr)
      have hdu : d ≤ u := by omega
      have hv : u+l ≤ n := huv ▸ hB (i+1)
      have hlp : 0 ≤ (l:ℝ)*((u:ℝ)+(l:ℝ)+1)*localScaleDecay d := by
        unfold localScaleDecay; positivity
      have hS : (∫ t in (1/2+a)..(1/2+2*a), blockLocalError u l d t) ≤ C*(L:ℝ)*((n:ℝ)+1)*δ := by
        have hSC : (∫ t in Ioc (1/2:ℝ) 1, blockLocalError u l d t) ≤ C*l*(u+l+1)*localScaleDecay d :=
          (hS₀ u l d hd hdu).trans (by nlinarith only [mul_le_mul_of_nonneg_right hC₀C hlp])
        have h := blockLaplace_local_shell_upper n u l d ha ha₁ hv hC.le hdec hSC
        exact h.trans (by gcongr)
      have hV : (∫ t in (1/2+a)..(1/2+2*a), blockJumpSquare (u+l) u t)-
          2*(l:ℝ)*(∫ t in (1/2+a)..(1/2+2*a), tilt t) ≤ 1900000000*(L:ℝ)*a^3 := by
        have h := (le_abs_self _).trans (physicalShell_changeBlock_moment_error u l ha ha')
        exact h.trans (by gcongr)
      have h := blockLaplace_common_step_shell_bound n u l L d hn₁ hdU hl ha ha₁ hQ hθ hη hρ hκ hδ
        (show 0 ≤ C*(d:ℝ)*a^2 by positivity) (show 0 ≤ C*(n:ℝ)*a^2 by positivity)
        (show 0 ≤ R*a^2 by positivity) f hf hD hW (hE u (hB i))
        (hE (u-2*d) ((Nat.sub_le _ _).trans (hB i))) hS hrate hV
      rw [huv] at h
      dsimp only [e]
      rw [ite_eq_right hi,hlag,← Nat.cast_sub hu]
      exact h
  have hDelayed := B.delayedError_shell_bound (logarithmicLaplaceLag n a) A Q a e (fun i _ => hStep i)
  have hSum : ∑ i ∈ range B.count, e i = Q^2/2*(1572*(L:ℝ)*a^2)+((n/L:ℕ):ℝ)*M := by
    rw [hcount,Finset.sum_range_succ']
    simp [e, add_comm, nsmul_eq_mul]
  have hcount' : ((n/L:ℕ):ℝ) ≤ (n:ℝ)/(L:ℝ) := by
    apply (le_div_iff₀ hL₀).mpr
    exact_mod_cast Nat.div_mul_le_self n L
  obtain ⟨g,hgi,hg,hgb⟩ := hDelayed
  refine ⟨⟨g,hgi,hg,hgb.trans ?_⟩,?_⟩
  · rw [hSum]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcount' hM)) hn₀.le
  · apply B.energySum_shell_bound hn₁ ha ha₁
    intro i _
    let u := B.cut i
    let v := B.cut (i+1)
    let l := v-u
    have hu : u ≤ v := B.mono (Nat.le_succ i)
    have h := blockLaplace_ordinary_step_shell_upper u l ha ha'
    rw [show u+l=v by exact Nat.add_sub_of_le hu] at h
    rw [← Nat.cast_sub hu]
    exact h.trans (by gcongr)

end Favard
