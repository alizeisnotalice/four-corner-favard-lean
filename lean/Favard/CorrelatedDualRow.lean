import Favard.CorrelatedDualSpline
import Favard.DualRowsSound

/-! Real inverse-square row from integer tests of the joint denominator. -/
noncomputable section
open Set MeasureTheory

namespace Favard.DualCorrelated

open DualRows (Template limb unit ratio cellWeight digit delta lo hi upper sum16)

def coarseKnots (r : Template) (M : ℕ) (k : ℤ) : ℕ :=
  if k.natAbs < M then limb r.ordinates k.natAbs else 0

def coarseProfile (r : Template) (M : ℕ) : ℝ → ℝ :=
  splineProfile M (fun k => (limb r.ordinates k:ℝ))

theorem coarseProfile_eq (r : Template) (M : ℕ) (x : ℝ) :
    coarseProfile r M x = knotSpline (fun k => (coarseKnots r M k:ℝ)) ((M:ℝ)*x) := by
  unfold coarseProfile splineProfile
  congr 1
  funext k
  by_cases hk : k.natAbs < M <;> simp [coarseKnots,hk]

structure Checked (r : Template) (M rhoNum rhoDen : ℕ) : Prop where
  size : r.R = r.D*M ∧ 0 < r.D ∧ (12:ℤ) ∣ (r.D:ℤ) ∧ 0 < M
  band : r.R ≤ r.A ∧ r.A < r.B ∧ 2*r.B ≤ 3*r.R
  positive : ∀ k < M, 0 < limb r.ordinates k
  edge : ∀ e : ℤ, -4*(r.R:ℤ) ≤ e → e < 4*(r.R:ℤ) → 0 < ratio r e ∧
    ∀ X : ℤ, X=e ∨ X=e+1 → ∀ Y : ℤ, 2*(r.A:ℤ) ≤ Y → Y ≤ 2*(r.B:ℤ) →
      2*unit*integerSpline (4*r.D) (coarseKnots r M) X ≤
        ratio r e*integerDenominator r.D M (coarseKnots r M) X Y
  rho_pos : 0 < rhoDen
  cell : ∀ i : ℤ, -(r.R:ℤ) ≤ i → i < (r.R:ℤ) →
    rhoDen*sum16 (upper r i) ≤ rhoNum*16*unit^3*cellWeight r i

theorem Checked.comparable {r : Template} {M a b : ℕ} (hc : Checked r M a b) :
    DualSpatial.Comparable (coarseProfile r M) := by
  let U := 1 + ∑ i : Fin M, (limb r.ordinates i.val:ℝ)
  have hU : 0 < U := by dsimp [U]; positivity
  have hM : (0:ℝ) < M := by exact_mod_cast hc.size.2.2.2
  refine ⟨(continuous_splineProfile _ _).measurable, 1, U*M, by norm_num, mul_pos hU hM, ?_⟩
  intro x
  apply splineProfile_tent_bounds hc.size.2.2.2
  intro k hk
  have h₀ : (1:ℝ) ≤ (limb r.ordinates k:ℝ) := by exact_mod_cast hc.positive k hk
  have h₁ : (limb r.ordinates k:ℝ) ≤ U := by
    have h := Finset.single_le_sum (f := fun i : Fin M => (limb r.ordinates i.val:ℝ))
      (fun i (_ : i ∈ Finset.univ) => by positivity) (Finset.mem_univ (⟨k,hk⟩ : Fin M))
    dsimp [U] at *
    linarith
  have h₂ : (k:ℝ)+1 ≤ M := by exact_mod_cast hk
  constructor
  · linarith only [h₀,(show 0 ≤ (k:ℝ)/M by positivity)]
  · rw [show U*M*(1-(k:ℝ)/M) = U*(M-k) by field_simp]
    nlinarith only [h₁,mul_le_mul_of_nonneg_left h₂ hU.le]

private theorem rpos {r : Template} {M a b : ℕ} (hc : Checked r M a b) : 0 < (r.R:ℝ) := by
  rw [hc.size.1,Nat.cast_mul]
  exact mul_pos (by exact_mod_cast hc.size.2.1) (by exact_mod_cast hc.size.2.2.2)

private theorem parameter_mem {r : Template} {M a b : ℕ} (hc : Checked r M a b)
    {u : ℝ} (hu : (r.R:ℝ)*u ∈ Icc (r.A:ℝ) (r.B:ℝ)) : u ∈ Icc (1:ℝ) (3/2) := by
  have hA : (r.R:ℝ) ≤ r.A := by exact_mod_cast hc.band.1
  have hB : 2*(r.B:ℝ) ≤ 3*(r.R:ℝ) := by exact_mod_cast hc.band.2.2
  exact ⟨(mul_le_mul_iff_right₀ (rpos hc)).mp (by linarith only [hu.1,hA]),
    (mul_le_mul_iff_right₀ (rpos hc)).mp (by linarith only [hu.2,hB])⟩

theorem Checked.ratio_bound {r : Template} {M a b : ℕ} (hc : Checked r M a b) {u x : ℝ}
    (hu : (r.R:ℝ)*u ∈ Icc (r.A:ℝ) (r.B:ℝ)) (hx : x ∈ Ioo (-1:ℝ) 1) :
    coarseProfile r M x / DualSpatial.L u (coarseProfile r M) x ≤
      (ratio r ⌊4*(r.R:ℝ)*x⌋:ℝ)/unit := by
  let X := 4*(r.R:ℝ)*x
  let Y := 2*(r.R:ℝ)*u
  let e := ⌊X⌋
  have hR := rpos hc
  have hxI : X ∈ Icc (e:ℝ) ((e:ℝ)+1) := ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩
  have hyI : Y ∈ Icc (2*(r.A:ℝ)) (2*(r.B:ℝ)) := by
    dsimp [Y]; exact ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
  have he₁ : -4*(r.R:ℤ) ≤ e := by
    apply Int.le_floor.mpr
    push_cast
    dsimp [X]; nlinarith only [mul_pos hR (sub_pos.mpr hx.1)]
  have he₂ : e < 4*(r.R:ℤ) := by
    apply Int.floor_lt.mpr
    push_cast
    dsimp [X]; nlinarith only [mul_pos hR (sub_pos.mpr hx.2)]
  obtain ⟨hvp,hedge⟩ := hc.edge e he₁ he₂
  have hbound := profileRatio_of_integer hc.size.2.1 hc.size.2.2.1 _
    _ e M unit (ratio r e) (coarseKnots r M) hxI hyI (by decide) hvp hedge
  have hD : (r.D:ℝ) ≠ 0 := by exact_mod_cast hc.size.2.1.ne'
  have hR' : (r.R:ℝ) = (r.D:ℝ)*(M:ℝ) := by exact_mod_cast hc.size.1
  have heq : X/(4*(r.D:ℝ)) = (M:ℝ)*x := by dsimp [X]; rw [hR']; field_simp
  have hden : profileDenominator r.D M (fun k => (coarseKnots r M k:ℝ)) X Y =
      transfer u (coarseProfile r M) x := by
    dsimp [X,Y]
    rw [hR',← mul_assoc, show 2*((r.D:ℝ)*M)*u = 2*(r.D:ℝ)*M*u by ring]
    have hnonzero : (r.D:ℤ) ≠ 0 := by exact_mod_cast hc.size.2.1.ne'
    rw [funext (coarseProfile_eq r M)]
    simpa only [Int.cast_natCast] using
      profileDenominator_eq_transfer (r.D:ℤ) hnonzero M (fun k => (coarseKnots r M k:ℝ)) u x
  rw [heq,hden,← coarseProfile_eq] at hbound
  have hU := parameter_mem hc hu
  have hp : 0 < DualSpatial.L u (coarseProfile r M) x :=
    (hc.comparable.next hU.1 hU.2).pos
      (lt_of_lt_of_le (sub_pos.mpr (abs_lt.mpr hx)) (le_max_left _ _))
  apply (div_le_iff₀ hp).mpr
  unfold DualSpatial.L
  change _ ≤ (ratio r e:ℝ)/unit * _
  linarith only [hbound]

private theorem shift_mem {r : Template} {M a b : ℕ} (hc : Checked r M a b)
    {u : ℝ} (hu : (r.R:ℝ)*u ∈ Icc (r.A:ℝ) (r.B:ℝ)) (d : DualSpatial.Digit) :
    (r.R:ℝ)*DualSpatial.shift u d ∈ Icc (lo r d:ℝ) (hi r d:ℝ) := by
  let t := ((r.R:ℝ)*u-r.A)/((r.B:ℝ)-r.A)
  have hd : 0 < (r.B:ℝ)-r.A := sub_pos.mpr (by exact_mod_cast hc.band.2.1)
  have ht : t ∈ Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr hu.1) hd.le,
    (div_le_one hd).mpr (by linarith only [hu.2])⟩
  have ht' : t*((r.B:ℝ)-r.A) = (r.R:ℝ)*u-r.A := div_mul_cancel₀ _ hd.ne'
  have hlabel (i : Fin 4) : r.R * transferDigit u i =
      (1-t)*(digit r r.A i:ℝ) + t*(digit r r.B i:ℝ) := by
    fin_cases i
    · change r.R*0 = (1-t)*(0:ℝ)+t*0; ring
    · change r.R*u = (1-t)*(r.A:ℝ)+t*r.B; linarith only [ht']
    · change r.R*(3-u) = (1-t)*((3*(r.R:ℤ)-r.A:ℤ):ℝ)+t*((3*(r.R:ℤ)-r.B:ℤ):ℝ)
      push_cast; linarith only [ht']
    · change r.R*3 = (1-t)*((3*(r.R:ℤ):ℤ):ℝ)+t*((3*(r.R:ℤ):ℤ):ℝ)
      push_cast; ring
  have he : (r.R:ℝ)*DualSpatial.shift u d =
      (1-t)*(delta r r.A d:ℝ) + t*(delta r r.B d:ℝ) := by
    simp only [DualSpatial.shift,delta,Int.cast_sub,mul_sub,hlabel]; ring
  rw [he]
  have hc₀ := sub_nonneg.mpr ht.2
  have hl₁ : (lo r d:ℝ) ≤ delta r r.A d := by exact_mod_cast min_le_left ..
  have hl₂ : (lo r d:ℝ) ≤ delta r r.B d := by exact_mod_cast min_le_right ..
  have hh₁ : (delta r r.A d:ℝ) ≤ hi r d := by exact_mod_cast le_max_left ..
  have hh₂ : (delta r r.B d:ℝ) ≤ hi r d := by exact_mod_cast le_max_right ..
  exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left hl₁ hc₀,mul_le_mul_of_nonneg_left hl₂ ht.1],
    by nlinarith only [mul_le_mul_of_nonneg_left hh₁ hc₀,mul_le_mul_of_nonneg_left hh₂ ht.1]⟩

private theorem sum16_real (v : DualSpatial.Digit → ℕ) :
    (sum16 v:ℝ) = ∑ d, (v d:ℝ) := by
  simp [sum16,Fintype.sum_prod_type,Fin.sum_univ_succ]; ring

theorem Checked.pointwise {r : Template} {M a b : ℕ} (hc : Checked r M a b)
    {u y : ℝ} (hu : (r.R:ℝ)*u ∈ Icc (r.A:ℝ) (r.B:ℝ)) (hy : y ∈ Ioo (-1:ℝ) 1) :
    DualSpatial.dual u (DualSpatial.coeff 2 u (DualRows.weight r) (coarseProfile r M)) y ≤
      ((a:ℝ)/b)*DualRows.weight r y := by
  let i := ⌊(r.R:ℝ)*y⌋
  have hR := rpos hc
  have hu' := parameter_mem hc hu
  have hdigit (k : Fin 4) : transferDigit u k ∈ Icc (0:ℝ) 3 := by
    fin_cases k
    · change 0 ≤ (0:ℝ) ∧ (0:ℝ) ≤ 3; norm_num
    · change 0 ≤ u ∧ u ≤ 3; constructor <;> linarith only [hu'.1,hu'.2]
    · change 0 ≤ 3-u ∧ 3-u ≤ 3; constructor <;> linarith only [hu'.1,hu'.2]
    · change 0 ≤ (3:ℝ) ∧ (3:ℝ) ≤ 3; norm_num
  have hi₁ : -(r.R:ℤ) ≤ i := by
    apply Int.le_floor.mpr; push_cast; nlinarith only [mul_pos hR (sub_pos.mpr hy.1)]
  have hi₂ : i < (r.R:ℤ) := by
    apply Int.floor_lt.mpr; push_cast; nlinarith only [mul_pos hR (sub_pos.mpr hy.2)]
  have hm₁ : (i:ℝ) ≤ r.R*y := Int.floor_le _
  have hm₂ : r.R*y < (i:ℝ)+1 := Int.lt_floor_add_one _
  have hunit : 0 < (unit:ℝ) := by norm_num [unit]
  have hterm (d : DualSpatial.Digit) :
      (unit:ℝ)^3 * DualSpatial.coeff 2 u (DualRows.weight r) (coarseProfile r M)
        ((y-DualSpatial.shift u d)/4) ≤ (upper r i d:ℝ) := by
    let x := (y-DualSpatial.shift u d)/4
    let e := ⌊4*(r.R:ℝ)*x⌋
    have hx : x ∈ Ioo (-1:ℝ) 1 := by
      dsimp [x,DualSpatial.shift]
      constructor <;> linarith only [(hdigit d.1).1,(hdigit d.1).2,(hdigit d.2).1,
        (hdigit d.2).2,hy.1,hy.2]
    have hshift := shift_mem hc hu d
    have he' : 4*(r.R:ℝ)*x = (r.R:ℝ)*y-(r.R:ℝ)*DualSpatial.shift u d := by dsimp [x]; ring
    have he₀ : i-hi r d ≤ e := by
      apply Int.le_floor.mpr; rw [he']; push_cast; linarith only [hm₁,hshift.2]
    have he₁ : e ≤ i-lo r d := by
      apply Int.lt_add_one_iff.mp
      apply Int.floor_lt.mpr; rw [he']; push_cast; linarith only [hm₂,hshift.1]
    have hw : DualRows.weight r x = (cellWeight r (e/4):ℝ) := by
      dsimp [DualRows.weight,e]; congr 2
      have hh := Int.floor_div_natCast (4*(r.R:ℝ)*x) 4
      norm_num only [Nat.cast_ofNat] at hh
      rw [← hh]
      congr 1; ring
    have hrat := hc.ratio_bound hu hx
    have hrat' : (unit:ℝ) * (coarseProfile r M x / DualSpatial.L u (coarseProfile r M) x) ≤
        (ratio r e:ℝ) := by
      rw [mul_comm]; exact (le_div_iff₀ hunit).mp hrat
    have hnn := div_nonneg (hc.comparable.nonneg x) ((hc.comparable.next hu'.1 hu'.2).nonneg x)
    have hp := pow_le_pow_left₀ (mul_nonneg hunit.le hnn) hrat' 3
    have hw' : 0 ≤ DualRows.weight r x := by rw [hw]; positivity
    have hh := mul_le_mul_of_nonneg_left hp hw'
    rw [mul_pow] at hh
    have hc₁ : (unit:ℝ)^3 * DualSpatial.coeff 2 u (DualRows.weight r) (coarseProfile r M) x ≤
        (cellWeight r (e/4):ℝ) * (ratio r e:ℝ)^3 := by
      convert hh using 1
      · unfold DualSpatial.coeff; ring
      · rw [hw]
    exact hc₁.trans (by exact_mod_cast DualRows.upper_ge r i e d he₀ he₁)
  have hs := Finset.sum_le_sum (fun d (_ : d ∈ (Finset.univ : Finset DualSpatial.Digit)) => hterm d)
  rw [← Finset.mul_sum, ← sum16_real] at hs
  have hcert : (b:ℝ)*(sum16 (upper r i):ℝ) ≤ (a:ℝ)*16*(unit:ℝ)^3*DualRows.weight r y := by
    change _ ≤ _*(cellWeight r i:ℝ)
    exact_mod_cast hc.cell i hi₁ hi₂
  have hb : 0 < (b:ℝ) := by exact_mod_cast hc.rho_pos
  unfold DualSpatial.dual
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 16)).mpr
  apply (mul_le_mul_iff_right₀ (mul_pos hb (pow_pos hunit 3))).mp
  have hp := mul_le_mul_of_nonneg_left hs hb.le
  have he := div_mul_cancel₀ (a:ℝ) hb.ne'
  calc
    _ ≤ (a:ℝ)*16*(unit:ℝ)^3*DualRows.weight r y := by nlinarith only [hp,hcert]
    _ = _ := by rw [show (b:ℝ)*(unit:ℝ)^3*((a:ℝ)/b*DualRows.weight r y*16) =
      ((a:ℝ)/b*b)*16*(unit:ℝ)^3*DualRows.weight r y by ring,he]

theorem Checked.row {r : Template} {M a b : ℕ} (hc : Checked r M a b) {u : ℝ}
    (hu : (r.R:ℝ)*u ∈ Icc (r.A:ℝ) (r.B:ℝ)) :
    DualSpatial.Row 2 u ((a:ℝ)/b) (DualRows.weight r) (coarseProfile r M) :=
  (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun _ hy => hc.pointwise hu hy)

end Favard.DualCorrelated
