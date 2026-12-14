import Favard.CorrelatedDualGeometry
import Favard.SplineGrid

/-! Exact lower interpolation for the common-parameter coarse spline sum. -/
noncomputable section
open Set Finset

namespace Favard.DualCorrelated

private def flatCut (m : ℤ) : Cut :=
  ⟨0,2*m,by norm_num [Set.mem_Icc],⟨m,rfl⟩,fun h => (h rfl).elim⟩

private def latticeCut (s b : ℤ) (hs : s ∈ Set.Icc (-2) 2) (hb : (12:ℤ) ∣ b) : Cut :=
  ⟨s,b,hs,dvd_trans (by decide) hb,fun _ => hb⟩

private theorem flatCut_real (a : ℤ) (X : ℝ) : (flatCut a).atReal X=2*(a:ℝ) := by
  simp [flatCut,Cut.atReal]

private theorem flatCut_int (a X : ℤ) : (flatCut a).atInt X=2*a := by
  simp [flatCut,Cut.atInt]

private theorem latticeCut_real (s b : ℤ) (hs) (hb) (X : ℝ) :
    (latticeCut s b hs hb).atReal X=(s:ℝ)*X+b := rfl

private theorem int_bounds_from_open_strip {e p q : ℤ} {x X : ℝ}
    (hx : x ∈ Set.Ioo (e:ℝ) ((e:ℝ)+1)) (hX : X ∈ Set.Icc (e:ℝ) ((e:ℝ)+1))
    (hp : (p:ℝ)≤x) (hq : x≤q) : (p:ℝ) ≤ X ∧ X ≤ q := by
  have hp' : p < e+1 := by exact_mod_cast hp.trans_lt hx.2
  have hq' : e < q := by exact_mod_cast hx.1.trans_le hq
  have hp₀ : p≤e := by omega
  have hq₀ : e+1≤q := by omega
  exact ⟨(by exact_mod_cast hp₀ : (p:ℝ)≤e).trans hX.1,hX.2.trans (by exact_mod_cast hq₀)⟩

/-- Choose lower and upper cuts of a single term's active knot interval.
Zero normal terms have only vertical walls, so no additional parameter cut. -/
private theorem termCuts (H c s k A B e : ℤ) (hH : (12:ℤ) ∣ H) (hc : c ∈ Set.Icc (-2) 2)
    {x y : ℝ} (hx : x ∈ Set.Ioo (e:ℝ) ((e:ℝ)+1)) (hy : y ∈ Set.Icc (2*(A:ℝ)) (2*(B:ℝ)))
    (hcell : (k:ℝ)*(H:ℝ) ≤ x+(c:ℝ)*y/2+(s:ℝ)*(H:ℝ) ∧
      x+(c:ℝ)*y/2+(s:ℝ)*(H:ℝ) ≤ ((k:ℝ)+1)*(H:ℝ)) :
    ∃ lo hi : Cut, lo.atReal x ≤ y ∧ y ≤ hi.atReal x ∧
      ∀ X Y : ℝ, X ∈ Set.Icc (e:ℝ) ((e:ℝ)+1) → lo.atReal X ≤ Y → Y ≤ hi.atReal X →
        (k:ℝ)*(H:ℝ) ≤ X+(c:ℝ)*Y/2+(s:ℝ)*(H:ℝ) ∧
        X+(c:ℝ)*Y/2+(s:ℝ)*(H:ℝ) ≤ ((k:ℝ)+1)*(H:ℝ) := by
  let p : ℤ := (k-s)*H
  let q : ℤ := (k+1-s)*H
  have hp : (12:ℤ) ∣ p := dvd_mul_of_dvd_right hH _
  have hq : (12:ℤ) ∣ q := dvd_mul_of_dvd_right hH _
  have hpR : (p:ℝ)=(k:ℝ)*H-(s:ℝ)*H := by dsimp [p]; push_cast; ring
  have hqR : (q:ℝ)=((k:ℝ)+1)*H-(s:ℝ)*H := by dsimp [q]; push_cast; ring
  have pc : (p:ℝ) ≤ x+(c:ℝ)*y/2 ∧ x+(c:ℝ)*y/2 ≤ q := by
    rw [hpR,hqR]
    exact ⟨by linarith only [hcell.1],by linarith only [hcell.2]⟩
  have hlo := hc.1
  have hhi := hc.2
  suffices ∃ lo hi : Cut, lo.atReal x ≤ y ∧ y ≤ hi.atReal x ∧
      ∀ X Y : ℝ, X ∈ Set.Icc (e:ℝ) ((e:ℝ)+1) → lo.atReal X ≤ Y → Y ≤ hi.atReal X →
        (p:ℝ) ≤ X+(c:ℝ)*Y/2 ∧ X+(c:ℝ)*Y/2 ≤ q by
    obtain ⟨lo,hi,h₀,h₁,h⟩ := this
    refine ⟨lo,hi,h₀,h₁,fun X Y hX hY hY' => ?_⟩
    have hp' := (h X Y hX hY hY').1
    have hq' := (h X Y hX hY hY').2
    rw [hpR] at hp'
    rw [hqR] at hq'
    exact ⟨by linarith only [hp'],by linarith only [hq']⟩
  interval_cases c
  · refine ⟨latticeCut 1 (-q) (by norm_num [Set.mem_Icc]) (dvd_neg.mpr hq),
      latticeCut 1 (-p) (by norm_num [Set.mem_Icc]) (dvd_neg.mpr hp),?_,?_,?_⟩
    · simp only [latticeCut_real,Int.cast_one,Int.cast_neg,one_mul]; norm_num at pc; linarith only [pc.2]
    · simp only [latticeCut_real,Int.cast_one,Int.cast_neg,one_mul]; norm_num at pc; linarith only [pc.1]
    · intro X Y _ hlo hhi
      simp only [latticeCut_real,Int.cast_one,Int.cast_neg,one_mul] at hlo hhi
      norm_num
      constructor <;> linarith only [hlo,hhi]
  · refine ⟨latticeCut 2 (-2*q) (by norm_num [Set.mem_Icc]) (dvd_mul_of_dvd_right hq _),
      latticeCut 2 (-2*p) (by norm_num [Set.mem_Icc]) (dvd_mul_of_dvd_right hp _),?_,?_,?_⟩
    · simp only [latticeCut_real,Int.cast_ofNat,Int.cast_neg,Int.cast_mul]; norm_num at pc; linarith only [pc.2]
    · simp only [latticeCut_real,Int.cast_ofNat,Int.cast_neg,Int.cast_mul]; norm_num at pc; linarith only [pc.1]
    · intro X Y _ hlo hhi
      simp only [latticeCut_real,Int.cast_ofNat,Int.cast_neg,Int.cast_mul] at hlo hhi
      norm_num
      constructor <;> linarith only [hlo,hhi]
  · refine ⟨flatCut A,flatCut B,by simpa only [flatCut_real] using hy.1,by simpa only [flatCut_real] using hy.2,?_⟩
    intro X Y hX _ _
    norm_num at pc ⊢
    exact int_bounds_from_open_strip hx hX pc.1 pc.2
  · refine ⟨latticeCut (-2) (2*p) (by norm_num [Set.mem_Icc]) (dvd_mul_of_dvd_right hp _),
      latticeCut (-2) (2*q) (by norm_num [Set.mem_Icc]) (dvd_mul_of_dvd_right hq _),?_,?_,?_⟩
    · simp only [latticeCut_real,Int.cast_ofNat,Int.cast_neg,Int.cast_mul]; norm_num at pc; linarith only [pc.1]
    · simp only [latticeCut_real,Int.cast_ofNat,Int.cast_neg,Int.cast_mul]; norm_num at pc; linarith only [pc.2]
    · intro X Y _ hlo hhi
      simp only [latticeCut_real,Int.cast_ofNat,Int.cast_neg,Int.cast_mul] at hlo hhi
      norm_num
      constructor <;> linarith only [hlo,hhi]
  · refine ⟨latticeCut (-1) p (by norm_num [Set.mem_Icc]) hp,
      latticeCut (-1) q (by norm_num [Set.mem_Icc]) hq,?_,?_,?_⟩
    · simp only [latticeCut_real,Int.cast_one,Int.cast_neg]; norm_num at pc; linarith only [pc.1]
    · simp only [latticeCut_real,Int.cast_one,Int.cast_neg]; norm_num at pc; linarith only [pc.2]
    · intro X Y _ hlo hhi
      simp only [latticeCut_real,Int.cast_one,Int.cast_neg] at hlo hhi
      norm_num
      constructor <;> linarith only [hlo,hhi]

def coarseSplineDenominator {ι : Type*} [Fintype ι] (H : ℤ) (w : ℤ → ℝ)
    (c s : ι → ℤ) (v : ι → ℝ) (X Y : ℝ) : ℝ :=
  ∑ i, v i * knotSpline w ((X+(c i:ℝ)*Y/2+(s i:ℝ)*(H:ℝ))/(H:ℝ))

private theorem coarseSplineDenominator_on_cell {ι : Type*} [Fintype ι]
    (H : ℤ) (hH : 0 < H) (w : ℤ → ℝ) (c s k : ι → ℤ) (v : ι → ℝ) :
    ∃ α β χ : ℝ, ∀ X Y : ℝ,
      (∀ i, (k i:ℝ)*(H:ℝ) ≤ X+(c i:ℝ)*Y/2+(s i:ℝ)*(H:ℝ) ∧
       X+(c i:ℝ)*Y/2+(s i:ℝ)*(H:ℝ) ≤ ((k i:ℝ)+1)*(H:ℝ)) →
      coarseSplineDenominator H w c s v X Y = α*X+β*Y+χ := by
  let m (i : ι) := w (k i+1)-w (k i)
  refine ⟨∑ i, v i*m i/H, ∑ i, v i*m i*c i/(2*H),
    ∑ i, v i*(w (k i)+m i*((s i:ℝ)-k i)), ?_⟩
  intro X Y h
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
  have hg (i : ι) : v i * knotSpline w ((X+(c i:ℝ)*Y/2+(s i:ℝ)*H)/H) =
      (v i*m i/H)*X+(v i*m i*c i/(2*H))*Y+v i*(w (k i)+m i*((s i:ℝ)-k i)) := by
    let z := (X+(c i:ℝ)*Y/2+(s i:ℝ)*H)/H
    have hlo : (k i:ℝ) ≤ z := (le_div_iff₀ hH').mpr (h i).1
    have hhi : z ≤ (k i:ℝ)+1 := (div_le_iff₀ hH').mpr (h i).2
    change v i * knotSpline w z = _
    rw [show z = (k i:ℝ)+(z-k i) by ring,
      knotSpline_cell _ _ ⟨sub_nonneg.mpr hlo,by linarith only [hhi]⟩]
    dsimp [z,m]
    field_simp
    ring
  simp only [coarseSplineDenominator,hg,Finset.sum_add_distrib,← Finset.sum_mul]

/-- On each closed unit strip the linear interpolation of two uniform
integer-slice bounds is a lower bound for the joint spline sum. -/
theorem coarseSplineDenominator_lower {ι : Type*} [Fintype ι]
    (H A B e : ℤ) (hH₀ : 0 < H) (hH : (12:ℤ) ∣ H) (w : ℤ → ℝ)
    (c s : ι → ℤ) (v : ι → ℝ) (hc : ∀ i, c i ∈ Set.Icc (-2) 2)
    {x y C₀ C₁ : ℝ} (hx : x ∈ Set.Icc (e:ℝ) ((e:ℝ)+1))
    (hy : y ∈ Set.Icc (2*(A:ℝ)) (2*(B:ℝ)))
    (h₀ : ∀ Y : ℤ, 2*A ≤ Y → Y ≤ 2*B → C₀ ≤ coarseSplineDenominator H w c s v e Y)
    (h₁ : ∀ Y : ℤ, 2*A ≤ Y → Y ≤ 2*B →
      C₁ ≤ coarseSplineDenominator H w c s v ((e+1:ℤ):ℝ) Y) :
    (1-(x-e))*C₀+(x-e)*C₁ ≤ coarseSplineDenominator H w c s v x y := by
  classical
  have hclosed : IsClosed {X : ℝ | (1-(X-e))*C₀+(X-e)*C₁ ≤
      coarseSplineDenominator H w c s v X y} := by
    apply isClosed_le (by fun_prop)
    unfold coarseSplineDenominator
    fun_prop
  have hx' : x ∈ closure (Set.Ioo (e:ℝ) ((e:ℝ)+1)) := by
    rw [closure_Ioo (by linarith : (e:ℝ) ≠ (e:ℝ)+1)]
    exact hx
  apply (closure_minimal ?_ hclosed) hx'
  intro X hX
  let z (i : ι) := (X+(c i:ℝ)*y/2+(s i:ℝ)*H)/H
  let k (i : ι) := ⌊z i⌋
  have hD : 0 < (H:ℝ) := by exact_mod_cast hH₀
  have hk (i : ι) : (k i:ℝ)*(H:ℝ) ≤ X+(c i:ℝ)*y/2+(s i:ℝ)*H ∧
      X+(c i:ℝ)*y/2+(s i:ℝ)*H ≤ ((k i:ℝ)+1)*H :=
    ⟨(le_div_iff₀ hD).mp (Int.floor_le (z i)),
      (div_le_iff₀ hD).mp (Int.lt_floor_add_one (z i)).le⟩
  choose l r hl hr hcell using fun i => termCuts H (c i) (s i) (k i) A B e hH (hc i) hX hy (hk i)
  let lo : Option ι → Cut := fun i => i.elim (flatCut A) l
  let hi : Option ι → Cut := fun i => i.elim (flatCut B) r
  have hY (i : Option ι) : (lo i).atReal X ≤ y ∧ y ≤ (hi i).atReal X := by
    cases i with
    | none => simpa [lo,hi,flatCut_real] using hy
    | some i => exact ⟨hl i,hr i⟩
  obtain ⟨α,β,χ,ha⟩ := coarseSplineDenominator_on_cell H hH₀ w c s k v
  have hAffine (X' Y' : ℝ) (hX' : X' ∈ Set.Icc (e:ℝ) ((e:ℝ)+1))
      (hY' : ∀ i, (lo i).atReal X' ≤ Y' ∧ Y' ≤ (hi i).atReal X') :=
    ha X' Y' (fun i => hcell i X' Y' hX' (hY' (some i)).1 (hY' (some i)).2)
  exact strip_affine_lower lo hi _ e hX hY hAffine
    (fun Y h => h₀ Y (by simpa [lo,flatCut_int] using (h none).1)
      (by simpa [hi,flatCut_int] using (h none).2))
    (fun Y h => h₁ Y (by simpa [lo,flatCut_int] using (h none).1)
      (by simpa [hi,flatCut_int] using (h none).2))

private def normal (i : Fin 3 × Fin 3) : ℤ := gridNormal i.1 i.2
private def translate (M : ℕ) (i : Fin 3 × Fin 3) : ℤ := 3*(M:ℤ)*((i.2.val:ℤ)-1)
private def multiplicity (i : Fin 3 × Fin 3) : ℝ :=
  (2-|transferStep i.1|)*(2-|transferStep i.2|)

private theorem normal_range (i : Fin 3 × Fin 3) : normal i ∈ Set.Icc (-2) 2 := by
  have hi := i.1.isLt
  have hj := i.2.isLt
  change -2 ≤ (i.1.val:ℤ)-i.2.val ∧ (i.1.val:ℤ)-i.2.val ≤ 2
  omega

def profileDenominator (H : ℤ) (M : ℕ) (w : ℤ → ℝ) (X Y : ℝ) : ℝ :=
  coarseSplineDenominator H w normal (translate M) multiplicity X Y

/-- Identify the sum with the actual transfer, in coordinates
`X = 4*H*M*x` and `Y = 2*H*M*u`. -/
theorem profileDenominator_eq_transfer (H : ℤ) (hH : H ≠ 0) (M : ℕ) (w : ℤ → ℝ) (u x : ℝ) :
    profileDenominator H M w (4*(H:ℝ)*M*x) (2*(H:ℝ)*M*u) =
      transfer u (fun z => knotSpline w ((M:ℝ)*z)) x := by
  have hH' : (H:ℝ) ≠ 0 := by exact_mod_cast hH
  rw [transfer_eq_weighted]
  simp only [profileDenominator,coarseSplineDenominator,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold multiplicity
  congr 2
  simp only [normal,gridNormal,translate,transferStep,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    Int.cast_ofNat,Int.cast_one]
  field_simp
  ring

theorem profileDenominator_lower (H A B e : ℤ) (hH₀ : 0 < H) (hH : (12:ℤ) ∣ H)
    (M : ℕ) (w : ℤ → ℝ) {x y C₀ C₁ : ℝ} (hx : x ∈ Set.Icc (e:ℝ) ((e:ℝ)+1))
    (hy : y ∈ Set.Icc (2*(A:ℝ)) (2*(B:ℝ)))
    (h₀ : ∀ Y : ℤ, 2*A ≤ Y → Y ≤ 2*B → C₀ ≤ profileDenominator H M w e Y)
    (h₁ : ∀ Y : ℤ, 2*A ≤ Y → Y ≤ 2*B → C₁ ≤ profileDenominator H M w ((e+1:ℤ):ℝ) Y) :
    (1-(x-e))*C₀+(x-e)*C₁ ≤ profileDenominator H M w x y :=
  coarseSplineDenominator_lower H A B e hH₀ hH w _ _ _ normal_range hx hy h₀ h₁

/-- The two integer endpoint checks bound the quotient of the coarse profile
by its normalized transfer throughout one complete spatial edge. -/
theorem profileRatio_le (H A B e : ℤ) (hH₀ : 0 < H) (hH : (12:ℤ) ∣ H)
    (M : ℕ) (w : ℤ → ℝ) {x y v : ℝ} (hx : x ∈ Set.Icc (e:ℝ) ((e:ℝ)+1))
    (hy : y ∈ Set.Icc (2*(A:ℝ)) (2*(B:ℝ))) (hv : 0 < v)
    (h₀ : ∀ Y : ℤ, 2*A ≤ Y → Y ≤ 2*B →
      4*knotSpline w ((e:ℝ)/(4*(H:ℝ))) ≤ v*profileDenominator H M w e Y)
    (h₁ : ∀ Y : ℤ, 2*A ≤ Y → Y ≤ 2*B →
      4*knotSpline w (((e+1:ℤ):ℝ)/(4*(H:ℝ))) ≤
        v*profileDenominator H M w ((e+1:ℤ):ℝ) Y) :
    4*knotSpline w (x/(4*(H:ℝ))) ≤ v*profileDenominator H M w x y := by
  let a := 4*knotSpline w ((e:ℝ)/(4*(H:ℝ)))
  let b := 4*knotSpline w (((e+1:ℤ):ℝ)/(4*(H:ℝ)))
  have hblend := profileDenominator_lower H A B e hH₀ hH M w hx hy
    (C₀ := a/v) (C₁ := b/v)
    (fun Y hLo hHi => (div_le_iff₀ hv).mpr (by simpa [a,mul_comm] using h₀ Y hLo hHi))
    (fun Y hLo hHi => (div_le_iff₀ hv).mpr (by simpa [b,mul_comm] using h₁ Y hLo hHi))
  let t := x-e
  have ht : t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by dsimp [t]; linarith only [hx.1],by dsimp [t]; linarith only [hx.2]⟩
  have hscale : 0 < (4*H:ℤ) := by omega
  have hspline := knotSpline_refine w hscale e ht
  rw [show (e:ℝ)+t=x by dsimp [t]; ring] at hspline
  push_cast at hspline
  have hn : 4*knotSpline w (x/(4*(H:ℝ))) = (1-t)*a+t*b := by
    simp only [a,b,Int.cast_add,Int.cast_one]
    rw [hspline]
    ring
  rw [hn]
  change (1-t)*(a/v)+t*(b/v) ≤ _ at hblend
  calc
    (1-t)*a+t*b = ((1-t)*(a/v)+t*(b/v))*v := by field_simp
    _ ≤ profileDenominator H M w x y * v := mul_le_mul_of_nonneg_right hblend hv.le
    _ = v*profileDenominator H M w x y := mul_comm _ _

/-- The exact scaled spline value at an integer evaluation point. -/
def integerSpline (D : ℕ) (w : ℤ → ℕ) (X : ℤ) : ℕ :=
  let k := X/(D:ℤ)
  let t := (X%(D:ℤ)).toNat
  (D-t)*w k+t*w (k+1)

theorem integerSpline_exact {D : ℕ} (hD : 0 < D) (w : ℤ → ℕ) (X : ℤ) :
    (integerSpline D w X:ℝ) = (D:ℝ)*knotSpline (fun k => (w k:ℝ)) ((X:ℝ)/D) := by
  let k := X/(D:ℤ)
  let t := (X%(D:ℤ)).toNat
  have hD₀ : 0 < (D:ℤ) := by exact_mod_cast hD
  have hD₁ : 0 < (D:ℝ) := by positivity
  have ht₀ := Int.emod_nonneg X hD₀.ne'
  have ht₁ := Int.emod_lt_of_pos X hD₀
  have htI : (t:ℤ) = X%(D:ℤ) := Int.toNat_of_nonneg ht₀
  have htD : t ≤ D := by omega
  have hId : X = (D:ℤ)*k+t := by
    rw [htI]; exact (Int.mul_ediv_add_emod X D).symm
  have hId' : (X:ℝ) = (D:ℝ)*(k:ℝ)+(t:ℝ) := by exact_mod_cast hId
  have ht : (t:ℝ)/D ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hD₁).mpr (by exact_mod_cast htD)⟩
  have hX : (X:ℝ)/D = k+(t:ℝ)/D := by
    rw [hId']
    field_simp
  rw [hX,knotSpline_cell _ _ ht]
  change (((D-t)*w k+t*w (k+1):ℕ):ℝ) = _
  push_cast [Nat.cast_sub htD]
  field_simp

private def natMultiplicity (i : Fin 3 × Fin 3) : ℕ :=
  (2-((i.1.val:ℤ)-1).natAbs)*(2-((i.2.val:ℤ)-1).natAbs)

private theorem cast_multiplicity (i : Fin 3 × Fin 3) : (natMultiplicity i:ℝ) = multiplicity i := by
  rcases i with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> norm_num [natMultiplicity,multiplicity,transferStep]

/-- Twice the knot scale times the unnormalized transfer at a lattice point. -/
def integerDenominator (D M : ℕ) (w : ℤ → ℕ) (X Y : ℤ) : ℕ :=
  ∑ i : Fin 3 × Fin 3, natMultiplicity i *
    integerSpline (2*D) w (2*X+normal i*Y+2*translate M i*(D:ℤ))

theorem integerDenominator_exact {D : ℕ} (hD : 0 < D) (M : ℕ) (w : ℤ → ℕ) (X Y : ℤ) :
    (integerDenominator D M w X Y:ℝ) =
      2*(D:ℝ)*profileDenominator D M (fun k => (w k:ℝ)) X Y := by
  have hD' : (D:ℝ) ≠ 0 := by positivity
  simp only [integerDenominator,profileDenominator,coarseSplineDenominator, Nat.cast_sum,
    Nat.cast_mul,cast_multiplicity,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integerSpline_exact (by omega), Nat.cast_mul]
  push_cast
  have he :
      (2*(X:ℝ)+(normal i:ℝ)*(Y:ℝ)+2*(translate M i:ℝ)*(D:ℝ))/(2*(D:ℝ)) =
      ((X:ℝ)+(normal i:ℝ)*(Y:ℝ)/2+(translate M i:ℝ)*(D:ℝ))/(D:ℝ) := by
    field_simp
  rw [he]
  ring

def fastIntegerDenominator (D M : ℕ) (w : ℤ → ℕ) (X Y : ℤ) : ℕ :=
  let s := 6*(M:ℤ)*(D:ℤ)
  let S := integerSpline (2*D) w
  let P := fun t => S (2*X+t)+S (2*X-t)
  4*S (2*X)+2*P Y+2*P (s-Y)+P s+P (2*Y-s)

theorem fastIntegerDenominator_eq (D M : ℕ) (w : ℤ → ℕ) (X Y : ℤ) :
    fastIntegerDenominator D M w X Y = integerDenominator D M w X Y := by
  simp only [fastIntegerDenominator,integerDenominator,Fintype.sum_prod_type,Fin.sum_univ_succ,
    Fin.val_zero,Fin.val_succ,Fin.sum_univ_zero,add_zero,zero_add,normal,gridNormal,translate,
    natMultiplicity]
  norm_num
  ring_nf

theorem integerSpline_even {D : ℕ} (hD : 0 < D) (w : ℤ → ℕ)
    (hw : ∀ k, w (-k) = w k) (X : ℤ) :
    integerSpline D w (-X) = integerSpline D w X := by
  have h : (integerSpline D w (-X):ℝ) = (integerSpline D w X:ℝ) := by
    simp only [integerSpline_exact hD,Int.cast_neg,neg_div,
      knotSpline_even (fun k => (w k:ℝ)) (fun k => by rw [hw])]
  exact_mod_cast h

theorem integerDenominator_even {D : ℕ} (hD : 0 < D) (M : ℕ) (w : ℤ → ℕ)
    (hw : ∀ k, w (-k) = w k) (X Y : ℤ) :
    integerDenominator D M w (-X) Y = integerDenominator D M w X Y := by
  simp only [← fastIntegerDenominator_eq,fastIntegerDenominator]
  have hp (t : ℤ) : integerSpline (2*D) w (2*(-X)+t)+integerSpline (2*D) w (2*(-X)-t) =
      integerSpline (2*D) w (2*X+t)+integerSpline (2*D) w (2*X-t) := by
    rw [show 2*(-X)+t=-(2*X-t) by ring,show 2*(-X)-t=-(2*X+t) by ring,
      integerSpline_even (by omega) w hw,integerSpline_even (by omega) w hw,add_comm]
  rw [hp,hp,hp,hp,show 2*(-X)=-(2*X) by ring,integerSpline_even (by omega) w hw]

/-- A natural-number comparison at each lattice endpoint suffices for the
continuous cross-multiplied profile ratio. -/
theorem profileRatio_of_integer {D : ℕ} (hD₀ : 0 < D) (hD : (12:ℤ) ∣ (D:ℤ))
    (A B e : ℤ) (M unit v : ℕ) (w : ℤ → ℕ)
    {x y : ℝ} (hx : x ∈ Set.Icc (e:ℝ) ((e:ℝ)+1))
    (hy : y ∈ Set.Icc (2*(A:ℝ)) (2*(B:ℝ))) (hU : 0 < unit) (hv : 0 < v)
    (hgrid : ∀ X : ℤ, X = e ∨ X = e+1 → ∀ Y : ℤ, 2*A ≤ Y → Y ≤ 2*B →
      2*unit*integerSpline (4*D) w X ≤ v*integerDenominator D M w X Y) :
    4*knotSpline (fun k => (w k:ℝ)) (x/(4*(D:ℝ))) ≤
      ((v:ℝ)/unit)*profileDenominator D M (fun k => (w k:ℝ)) x y := by
  have hp : 0 < (unit:ℝ) := by positivity
  have hPair (X Y : ℤ) (hX : X = e ∨ X = e+1) (hY : 2*A ≤ Y) (hY' : Y ≤ 2*B) :
      4*knotSpline (fun k => (w k:ℝ)) ((X:ℝ)/(4*(D:ℝ))) ≤
        ((v:ℝ)/unit)*profileDenominator D M (fun k => (w k:ℝ)) X Y := by
    have hc : 2*(unit:ℝ)*(integerSpline (4*D) w X:ℝ) ≤
        (v:ℝ)*(integerDenominator D M w X Y:ℝ) := by exact_mod_cast hgrid X hX Y hY hY'
    rw [integerSpline_exact (by omega),integerDenominator_exact hD₀,Nat.cast_mul] at hc
    norm_num at hc
    have hD' : 0 < 2*(D:ℝ) := by positivity
    have hd := (mul_le_mul_iff_right₀ hD').mp (show
      (2*(D:ℝ))*(unit*(4*knotSpline (fun k => (w k:ℝ)) ((X:ℝ)/(4*(D:ℝ))))) ≤
      (2*(D:ℝ))*((v:ℝ)*profileDenominator D M (fun k => (w k:ℝ)) X Y) by
        convert hc using 1 <;> ring)
    calc
      4*knotSpline (fun k => (w k:ℝ)) ((X:ℝ)/(4*(D:ℝ))) =
          ((unit:ℝ)*(4*knotSpline (fun k => (w k:ℝ)) ((X:ℝ)/(4*(D:ℝ)))))/unit := by
        field_simp
      _ ≤ ((v:ℝ)*profileDenominator D M (fun k => (w k:ℝ)) X Y)/unit :=
        div_le_div_of_nonneg_right hd hp.le
      _ = _ := by ring
  exact profileRatio_le D A B e (by exact_mod_cast hD₀) hD M _ hx hy
    (div_pos (by positivity) hp) (fun Y => hPair e Y (Or.inl rfl))
    (fun Y => hPair (e+1) Y (Or.inr rfl))

end Favard.DualCorrelated
