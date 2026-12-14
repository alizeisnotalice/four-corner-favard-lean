import Favard.BalancedHistoryCheck

/-! Read the two checked stage inequalities and endpoint from the integer schedule. -/
namespace Favard.BalancedSchedule

def cutShort (S : Nat) : Nat := 1000*(Q/2+S)
def cutLong (S d : Nat) : Nat := max (cutShort S) (2000*(Q/2+S)-1033*d)

def stageTest (op : Array Law) (caps : Array (Nat × Nat)) (z : Zone)
    (i : Nat) (prev : Law) (S₀ Y₀ : Nat) (current : Law) (st : Stage) : Bool :=
  let S := st.short*billionth
  let Y := st.long*billionth
  let sc := cutShort S
  let lc := cutLong S current.d
  if i = 0 then
    st.shortOpp == 3 && st.longOpp == 3 &&
    z.eta*sc < 1000*current.d*S && z.eta*lc < 1000*current.d*Y
  else
    st.shortOpp < 4 && st.longOpp < 4 &&
    checkDirection i st.shortOpp S S₀ caps[st.shortOpp]!.1 sc current.d
      current prev op[st.shortOpp]! &&
    checkDirection i st.longOpp Y Y₀ caps[st.longOpp]!.2 lc current.d
      current prev op[st.longOpp]!

def endpointTest (z : Zone) (layer : Layer) (i Y : Nat) : Bool :=
  i == 193 && layer.total ≤ 999000993 &&
    1000*(5*Y+layer.right*millionth)+1033*z.logRho < 5000*(layer.total*billionth)

theorem checkStages_cons_iff
    {op : Array Law} {caps : Array (Nat × Nat)} {z : Zone} {layer : Layer}
    {i S₀ Y₀ : Nat} {prev current : Law} {laws : List Law} {st : Stage} {stages : List Stage} :
    checkStages op caps z layer i prev S₀ Y₀ (current::laws) (st::stages) = true ↔
      current.d ≠ 0 ∧ stageTest op caps z i prev S₀ Y₀ current st = true ∧
      checkStages op caps z layer (i+1) current (st.short*billionth) (st.long*billionth) laws stages = true := by
  rw [checkStages]
  change (if current.d = 0 then false
    else if !stageTest op caps z i prev S₀ Y₀ current st then false
    else checkStages op caps z layer (i+1) current (st.short*billionth)
      (st.long*billionth) laws stages) = true ↔ _
  by_cases h : current.d = 0 <;>
    cases hh : stageTest op caps z i prev S₀ Y₀ current st <;> simp [h,hh]

set_option maxRecDepth 12000 in
theorem terminal_of_checkStages
    {op : Array Law} {caps : Array (Nat × Nat)} {z : Zone} {layer : Layer}
    {i S₀ Y₀ : Nat} {prev : Law} {laws : List Law} {stages : List Stage}
    (h : checkStages op caps z layer i prev S₀ Y₀ laws stages = true) :
    endpointTest z layer (i+stages.length) ((stages.getLast?.map
      (fun st => st.long*billionth)).getD Y₀) = true := by
  induction stages generalizing i S₀ Y₀ prev laws with
  | nil =>
    cases laws with
    | nil =>
      simp only [List.length_nil,Nat.add_zero,List.getLast?_nil,Option.map_none,Option.getD_none]
      unfold endpointTest
      rw [checkStages] at h
      exact h
    | cons => simp [checkStages] at h
  | cons st stages ih =>
    cases laws with
    | nil => simp [checkStages] at h
    | cons current laws =>
      obtain ⟨_,_,ht⟩ := checkStages_cons_iff.mp h
      have h' := ih (i:=i+1) (S₀:=st.short*billionth) (Y₀:=st.long*billionth)
        (prev:=current) (laws:=laws) ht
      cases stages with
      | nil => simpa using h'
      | cons s l =>
        have he : i+1+(s::l).length = i+(st::s::l).length := by simp; omega
        rw [he] at h'
        cases hz : (s::l).getLast? with
        | none => simp at hz
        | some v => simpa [List.getLast?_cons,hz] using h'

theorem checkLayer_exists_stages
    {op : Array Law} {logs : Array (Array Nat)} {z : Zone} {layer : Layer} {laws : List Law}
    (h : checkLayer laws op logs z layer = true) :
    ∃ caps : Array (Nat × Nat), checkStages op caps z layer 0 default 0 0 laws layer.stages = true := by
  unfold checkLayer at h
  simp only [bind,Option.bind] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · exact ⟨_,h⟩

/-- The integer direction test is the strict recurrence with the stored upper
enclosure on the log-normalization cost. -/
theorem checkDirection_sound {i h X old cap cut d : Nat} {current previous opposing : Law}
    (hd : 0 < d) (hc : checkDirection i h X old cap cut d current previous opposing = true) :
    let k := i+magnitude h-1
    let hi := k*current.psiHi+opposing.psiHi
    let lo := (k+1)*previous.psiLo
    (0 < k) ∧ lo < hi ∧
    (1+1/(k:ℝ))*((old:ℝ)/Q) + (1/(k:ℝ))*((cap:ℝ)/Q) +
      ((hi-lo:Nat):ℝ)/((k:ℝ)*Q) * ((cut:ℝ)/(1000*(d:ℝ))) < (X:ℝ)/Q := by
  let k : Nat := i+magnitude h-1
  let hi := k*current.psiHi+opposing.psiHi
  let lo := (k+1)*previous.psiLo
  have hc' : (0 < k ∧ lo < hi) ∧
      ((k+1)*old+cap)*1000*d+(hi-lo)*cut < k*X*1000*d := by
    simpa only [checkDirection,k,hi,lo,Bool.and_eq_true,decide_eq_true_eq] using hc
  obtain ⟨⟨hk,hlo⟩,hrec⟩ := hc'
  refine ⟨hk,hlo,?_⟩
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hQ : (0:ℝ) < Q := by norm_num [Q]
  have hrec' : (((k:ℝ)+1)*old+cap)*1000*d+((hi-lo:Nat):ℝ)*cut <
      (k:ℝ)*X*1000*d := by exact_mod_cast hrec
  change (1+1/(k:ℝ))*((old:ℝ)/Q) + (1/(k:ℝ))*((cap:ℝ)/Q) +
      ((hi-lo:Nat):ℝ)/((k:ℝ)*Q) * ((cut:ℝ)/(1000*(d:ℝ))) < (X:ℝ)/Q
  apply (mul_lt_mul_iff_of_pos_right (show 0 < (k:ℝ)*(Q:ℝ)*(1000*d) by positivity)).mp
  convert hrec' using 1 <;> field_simp [hk'.ne',hQ.ne',hd'.ne']

end Favard.BalancedSchedule
