import Favard.TriplePatternsIntegral
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.UniformOn

/-! One probability space for every split gap and every reveal depth. Each axis
has four independent binary strings, indexed by P,U,V,W in that order. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
namespace Favard.TripleFreeze
open TripleGeometry TriplePatterns

abbrev Row := Fin 2 × Fin 4
abbrev Omega := Row × ℕ → Bit

def law : Measure Omega := Measure.infinitePi (fun _ : Row × ℕ => uniformOn (univ : Set Bit))
instance : IsProbabilityMeasure law := by unfold law; infer_instance

def row (ω : Omega) (a : Fin 2) (b : Fin 4) (i : ℕ) := ω ((a,b),i)

def rowWord (n : ℕ) (ω : Omega) (a : Fin 2) (b : Fin 4) : Bits n :=
  List.Vector.ofFn (fun i => row ω a b i.val)

private theorem list_ofFn_stream (m : ℕ) (w : ℕ → Bit) :
    List.ofFn (fun i : Fin m => w i.val) = streamPrefix m w := by
  induction m generalizing w with
  | zero => rfl
  | succ m ih =>
    rw [List.ofFn_succ,streamPrefix]
    exact congrArg (List.cons (w 0)) (ih (fun i => w (i+1)))

theorem prefix_val (n : ℕ) (ω : Omega) (a : Fin 2) (b : Fin 4) :
    (rowWord n ω a b).val = streamPrefix n (row ω a b) := by
  change (List.Vector.ofFn _).toList = _
  rw [List.Vector.toList_ofFn,list_ofFn_stream]

def axis (j : ℕ) (ω : Omega) (a : Fin 2) : Axis :=
  ⟨bitValue (rowWord j ω a 0).val,streamValue (row ω a 1),streamValue (row ω a 2),
    streamValue (row ω a 3)⟩

def star (j m : ℕ) (ω : Omega) (a : Fin 2) : Axis :=
  ⟨bitValue (rowWord j ω a 0).val,bitValue (rowWord m ω a 1).val,
    bitValue (rowWord m ω a 2).val,bitValue (rowWord m ω a 3).val⟩

def tail (m : ℕ) (ω : Omega) (a : Fin 2) : Tail :=
  ⟨streamValue (fun i => row ω a 1 (i+m)),streamValue (fun i => row ω a 2 (i+m)),
    streamValue (fun i => row ω a 3 (i+m))⟩

def height (j : ℕ) (ω : Omega) := H (kernelScale (j+1)) (axis j ω 0) (axis j ω 1)
def center (j : ℕ) (ω : Omega) := zZero (kernelScale (j+1)) (axis j ω 0) (axis j ω 1)
def starHeight (j m : ℕ) (ω : Omega) := H (kernelScale (j+1)) (star j m ω 0) (star j m ω 1)
def starCenter (j m : ℕ) (ω : Omega) := zZero (kernelScale (j+1)) (star j m ω 0) (star j m ω 1)

private theorem prefix_bound (n : ℕ) (ω : Omega) (a : Fin 2) (b : Fin 4) :
    bitValue (rowWord n ω a b).val ∈ Icc 0 (1-kernelScale n) := by
  simpa only [(rowWord n ω a b).property] using bitValue_bounds (rowWord n ω a b).val

theorem star_admissible (j m : ℕ) (ω : Omega) (a : Fin 2) :
    (star j m ω a).Admissible (kernelScale (j+1)) := by
  have h (b : Fin 4) := prefix_bound m ω a b
  have h0 := prefix_bound j ω a 0
  have hu (b : Fin 4) : bitValue (rowWord m ω a b).val ∈ Icc 0 1 :=
    ⟨(h b).1,(h b).2.trans (sub_le_self _ (kernelScale_pos m).le)⟩
  refine ⟨⟨h0.1,?_⟩,hu 1,hu 2,hu 3⟩
  dsimp [star]; rw [kernelScale_succ]; linarith [h0.2]

theorem axis_admissible (j : ℕ) (ω : Omega) (a : Fin 2) :
    (axis j ω a).Admissible (kernelScale (j+1)) :=
  ⟨(star_admissible j 0 ω a).1,streamValue_unit _,streamValue_unit _,streamValue_unit _⟩

theorem tail_unit (m : ℕ) (ω : Omega) (a : Fin 2) : (tail m ω a).Unit :=
  ⟨streamValue_unit _,streamValue_unit _,streamValue_unit _⟩

theorem append_tail (j m : ℕ) (ω : Omega) (a : Fin 2) :
    (star j m ω a).append (kernelScale m) (tail m ω a) = axis j ω a := by
  simp only [star,tail,axis,Axis.append,Axis.mk.injEq,prefix_val]
  exact ⟨trivial,(stream_freezing m _).symm,(stream_freezing m _).symm,(stream_freezing m _).symm⟩

/-- All previously unrevealed tails appear linearly up to a deterministic 6d² error. -/
theorem linearization (j m : ℕ) (ω : Omega) :
    |height j ω-starHeight j m ω-kernelScale m*
      firstVariation (kernelScale (j+1)) (star j m ω 0) (star j m ω 1) (tail m ω 0) (tail m ω 1)| ≤
      6*(kernelScale m)^2 ∧ |center j ω-starCenter j m ω| ≤ kernelScale m := by
  have h := uniform_linearization (scale_bounds j).1 (scale_bounds j).2 (kernelScale_pos m).le
    _ _ _ _ (star_admissible j m ω 0) (star_admissible j m ω 1) (tail_unit m ω 0) (tail_unit m ω 1)
    ((append_tail j m ω 0).symm ▸ axis_admissible j ω 0)
    ((append_tail j m ω 1).symm ▸ axis_admissible j ω 1)
  simp only [append_tail] at h
  exact ⟨h.1,h.2.1⟩

theorem variation_bound {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1/4) {x y : Axis}
    (hx : x.Admissible g) (hy : y.Admissible g) {u v : Tail} (hu : u.Unit) (hv : v.Unit) :
    |firstVariation g x y u v| ≤ 5 := by
  obtain ⟨_,hz,hr,ha⟩ := parameter_bounds hg hg' hx hy
  have hz0 : 0 ≤ zZero g x y := by linarith [hz.1]
  have hz1 : 0 ≤ 1-zZero g x y := by linarith [hz.2]
  have h {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
      |mixed (zZero g x y) a b| ≤ 1 := by
    rw [abs_le]
    unfold mixed
    constructor <;> linarith [mul_nonneg hz1 ha.1,mul_le_of_le_one_right hz0 hb.2,
      mul_nonneg hz0 hb.1,mul_le_of_le_one_right hz1 ha.2]
  have hA : |1-g*r g x y| ≤ 2 := by
    rw [abs_of_nonneg (by linarith [ha.2] : 0 ≤ 1-g*r g x y)]
    linarith [ha.1]
  have hR : |r g x y| ≤ 2 := by rw [abs_of_nonneg (by linarith [hr.1] : 0 ≤ r g x y)]; exact hr.2
  have ab (a b : ℝ) : |a-b| ≤ |a|+|b| := by simpa using abs_sub_le a 0 b
  unfold firstVariation
  refine (ab _ _).trans ?_
  apply le_trans (add_le_add_left (ab _ _) _)
  rw [abs_mul,abs_mul]
  calc
    _ ≤ (1:ℝ)+2*1+2*1 := by
      exact add_le_add (add_le_add (h hu.2.1 hv.2.1) (mul_le_mul hA (h hu.1 hv.1) (abs_nonneg _) (by norm_num)))
        (mul_le_mul hR (h hu.2.2 hv.2.2) (abs_nonneg _) (by norm_num))
    _ = 5 := by norm_num

theorem height_variation (j m : ℕ) (ω : Omega) :
    |height j ω-starHeight j m ω| ≤ 11*kernelScale m := by
  let Y := firstVariation (kernelScale (j+1)) (star j m ω 0) (star j m ω 1) (tail m ω 0) (tail m ω 1)
  have hy : |Y| ≤ 5 := variation_bound (scale_bounds j).1 (scale_bounds j).2
    (star_admissible j m ω 0) (star_admissible j m ω 1) (tail_unit m ω 0) (tail_unit m ω 1)
  have hd := kernelScale_pos m
  have hd' : kernelScale m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hl := (linearization j m ω).1
  calc
    _ ≤ |height j ω-starHeight j m ω-kernelScale m*Y|+|kernelScale m*Y| := by
      simpa using abs_sub_le (height j ω-starHeight j m ω) (kernelScale m*Y) 0
    _ ≤ 6*(kernelScale m)^2+kernelScale m*5 := by
      rw [abs_mul,abs_of_pos hd]
      exact add_le_add hl (mul_le_mul_of_nonneg_left hy hd.le)
    _ ≤ _ := by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd')]

/-- Recorded lengths of P,U,V,W. The W length is allowed to differ from U,V. -/
def lengthAt (j m l : ℕ) (r : Row) := if r.2=0 then j else if r.2=3 then l else m
abbrev Keys (j m l : ℕ) := (r : Row) × Fin (lengthAt j m l r)
abbrev Snapshot (j m l : ℕ) := Keys j m l → Bit

def readKey {j m l : ℕ} (i : Keys j m l) : Row × ℕ := (i.1,i.2.val)
def snapshot (j m l : ℕ) (ω : Omega) : Snapshot j m l := fun i => ω (readKey i)

theorem measurable_snapshot (j m l : ℕ) : Measurable (snapshot j m l) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (readKey i)

theorem law_snapshot (j m l : ℕ) :
    law.map (snapshot j m l) = uniformOn (univ : Set (Snapshot j m l)) := by
  have hi : Function.Injective (@readKey j m l) := by
    rintro ⟨r,i⟩ ⟨r',i'⟩ h
    obtain ⟨rfl,he⟩ := Prod.mk.inj h
    exact congrArg (Sigma.mk r) (Fin.ext he)
  change (Measure.infinitePi (fun _ : Row × ℕ => uniformOn (univ : Set Bit))).map
    (fun ω (i : Keys j m l) => ω (readKey i)) = _
  rw [Measure.map_infinitePi_infinitePi_of_inj hi,Measure.infinitePi_eq_pi]
  simpa using (uniformOn_pi (ι := Keys j m l) (f := fun _ => (univ : Set Bit))).symm

/-- All frozen probabilities are computed on the same infinite product measure. -/
def reveal (s : ℕ) := 3*s/4

def Active (G : Set ℝ) (C : ℝ) (j s : ℕ) : Set Omega :=
  {ω | ∃ η : Omega, snapshot j (reveal s) (reveal s) η = snapshot j (reveal s) (reveal s) ω ∧
    ∃ z ∈ G, |center j η-z| ≤ C*kernelScale (reveal s)}

theorem active_measurable (G : Set ℝ) (C : ℝ) (j s : ℕ) : MeasurableSet (Active G C j s) := by
  let good : Set (Snapshot j (reveal s) (reveal s)) := {u | ∃ η : Omega,
    snapshot j (reveal s) (reveal s) η = u ∧ ∃ z ∈ G, |center j η-z| ≤ C*kernelScale (reveal s)}
  exact (measurable_snapshot ..) (MeasurableSet.of_discrete (s := good))

theorem snapshot_mono {j a b : ℕ} (hab : a ≤ b) {ω η : Omega}
    (h : snapshot j b b η=snapshot j b b ω) : snapshot j a a η=snapshot j a a ω := by
  funext i
  have hh : lengthAt j a a i.1 ≤ lengthAt j b b i.1 := by
    unfold lengthAt; split_ifs <;> omega
  let i' : Keys j b b := ⟨i.1,⟨i.2.val,i.2.isLt.trans_le hh⟩⟩
  exact congrFun h i'

theorem scale_antitone : Antitone kernelScale := by
  intro a b hab
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hab

theorem active_antitone (G : Set ℝ) {C : ℝ} (hC : 0 ≤ C) (j : ℕ) : Antitone (Active G C j) := by
  intro a b hab ω h
  have hm : reveal a ≤ reveal b := by unfold reveal; omega
  obtain ⟨η,he,z,hz,hd⟩ := h
  exact ⟨η,snapshot_mono hm he,z,hz,hd.trans (mul_le_mul_of_nonneg_left (scale_antitone hm) hC)⟩

/-- Each previously unseen row restarts at its own first unobserved bit. -/
def shifted (j m l : ℕ) (ω : Omega) : Omega :=
  fun i => ω (i.1,lengthAt j m l i.1+i.2)

theorem law_snapshot_shifted (j m l : ℕ) :
    law.map (fun ω => (snapshot j m l ω,shifted j m l ω)) =
      (uniformOn (univ : Set (Snapshot j m l))).prod law := by
  let full := fun (r : Row × ℕ) => r.2 < lengthAt j m l r.1
  let S : Set (Row × ℕ) := {r | full r}
  have hind : iIndepFun (fun i (ω : Omega) => ω i) law :=
    iIndepFun_infinitePi (P := fun _ : Row × ℕ => uniformOn (univ : Set Bit))
      (X := fun _ b => b) (fun _ => measurable_id)
  have h := hind.indepFun_set S Sᶜ disjoint_compl_right (fun i => measurable_pi_apply i)
  let f : (S → Bit) → Snapshot j m l := fun p i => p ⟨readKey i,i.2.isLt⟩
  let g : ((Sᶜ : Set (Row × ℕ)) → Bit) → Omega := fun p i => p ⟨(i.1,lengthAt j m l i.1+i.2),by
    change ¬ lengthAt j m l i.1+i.2 < lengthAt j m l i.1; omega⟩
  have hfun : IndepFun (snapshot j m l) (shifted j m l) law :=
    h.comp (measurable_pi_iff.mpr (fun i => (measurable_pi_apply _ : Measurable (fun p : S → Bit => f p i))))
      (measurable_pi_iff.mpr (fun i => (measurable_pi_apply _ : Measurable (fun p : (Sᶜ : Set (Row × ℕ)) → Bit => g p i))))
  have hm : Measurable (shifted j m l) := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  rw [hfun.map_prod_eq_prod_map_map (measurable_snapshot ..).aemeasurable hm.aemeasurable,law_snapshot]
  congr 1
  have hi : Function.Injective (fun i : Row × ℕ => (i.1,lengthAt j m l i.1+i.2)) := by
    rintro ⟨r,i⟩ ⟨r',i'⟩ he
    obtain ⟨rfl,hh⟩ := Prod.mk.inj he
    exact congrArg (Prod.mk r) (Nat.add_left_cancel hh)
  exact Measure.map_infinitePi_infinitePi_of_inj hi

def readRow {j m l : ℕ} (u : Snapshot j m l) (a : Fin 2) (b : Fin 4) :
    Bits (lengthAt j m l (a,b)) := List.Vector.ofFn fun i => u ⟨(a,b),i⟩

def readStar (j m : ℕ) (u : Snapshot j m m) (a : Fin 2) : Axis :=
  ⟨bitValue (readRow u a 0).val,bitValue (readRow u a 1).val,
    bitValue (readRow u a 2).val,bitValue (readRow u a 3).val⟩

theorem star_read (j m : ℕ) (ω : Omega) (a : Fin 2) :
    readStar j m (snapshot j m m ω) a = star j m ω a := by
  unfold readStar star readRow rowWord snapshot row readKey
  simp [lengthAt]

theorem star_congr {j m : ℕ} {ω η : Omega} (h : snapshot j m m ω=snapshot j m m η) (a : Fin 2) :
    star j m ω a=star j m η a := by rw [← star_read,← star_read,h]

theorem measurable_starHeight (j m : ℕ) : Measurable (starHeight j m) := by
  have hh := (measurable_of_countable (f := fun u : Snapshot j m m =>
    H (kernelScale (j+1)) (readStar j m u 0) (readStar j m u 1))).comp
    (measurable_snapshot ..)
  change Measurable (fun ω => H (kernelScale (j+1)) (star j m ω 0) (star j m ω 1))
  simpa only [Function.comp_def,star_read] using hh

theorem measurable_center_height (j : ℕ) : Measurable (center j) ∧ Measurable (height j) := by
  have hv (a : Fin 2) (b : Fin 4) : Measurable (fun ω : Omega => streamValue (row ω a b)) := by
    unfold streamValue Real.ofDigits
    apply Measurable.tsum
    intro n
    unfold Real.ofDigitsTerm
    exact ((measurable_of_countable (f := fun b : Bit => ((streamDigit b).val : ℝ))).comp
      (measurable_pi_apply ((a,b),n))).mul_const _
  have hp (a : Fin 2) : Measurable (fun ω : Omega => bitValue (rowWord j ω a 0).val) := by
    have h := (measurable_of_countable (f := fun u : Snapshot j 0 0 =>
      (readStar j 0 u a).P)).comp (measurable_snapshot ..)
    simpa only [Function.comp_def,star_read,star] using h
  unfold center height zZero H S Axis.B Axis.A axis
  constructor <;> fun_prop

/-- A measurable choice of a point of G for each good finite snapshot.
No measurability of a selection from a continuum is needed. -/
def goodAngle (G : Set ℝ) (C : ℝ) (j s : ℕ) (u : Snapshot j (reveal s) (reveal s)) : ℝ := by
  classical
  exact if h : ∃ z ∈ G, ∃ η : Omega, snapshot j (reveal s) (reveal s) η=u ∧
      |center j η-z| ≤ C*kernelScale (reveal s) then h.choose else 0

theorem goodAngle_spec {G : Set ℝ} {C : ℝ} {j s : ℕ} {ω : Omega} (ha : ω ∈ Active G C j s) :
    let gz := goodAngle G C j s (snapshot j (reveal s) (reveal s) ω)
    gz ∈ G ∧ |starCenter j (reveal s) ω-gz| ≤ (C+1)*kernelScale (reveal s) := by
  classical
  obtain ⟨η,he,z,hz,hh⟩ := ha
  have hex : ∃ z ∈ G, ∃ η : Omega, snapshot j (reveal s) (reveal s) η =
      snapshot j (reveal s) (reveal s) ω ∧ |center j η-z| ≤ C*kernelScale (reveal s) :=
    ⟨z,hz,η,he,hh⟩
  simp only [goodAngle,dite_eq_left hex]
  obtain ⟨hc,ξ,hm,hz'⟩ := hex.choose_spec
  refine ⟨hc,?_⟩
  have he' : starCenter j (reveal s) ξ=starCenter j (reveal s) ω := by
    simp only [starCenter,star_congr hm]
  have ht := (linearization j (reveal s) ξ).2
  rw [← he']
  calc
    _ ≤ |starCenter j (reveal s) ξ-center j ξ| + |center j ξ-hex.choose| := abs_sub_le _ _ _
    _ ≤ _ := by rw [abs_sub_comm (starCenter ..)]; linarith

end Favard.TripleFreeze
