import Favard.LaggedScheduleLaws
import Favard.BalancedHistoryDiscCost

/-! Interpretation of both verified recurrences at every delayed stage. -/

noncomputable section
namespace Favard.LaggedSchedule
open BalancedSchedule

def stageData (p : Fin 6) (i : ℕ) : Stage := getStage (layerData p) i
def d (i : ℕ) : ℝ := (lawGrid[i]!.d:ℝ)/Q
def short (p : Fin 6) (i : ℕ) : ℝ := (stageData p i).short/1000000000
def long (p : Fin 6) (i : ℕ) : ℝ := (stageData p i).long/1000000000
def opponentIndex (p : Fin 6) (i : ℕ) (isLong : Bool) : ℕ :=
  if isLong then (stageData p i).longOpp else (stageData p i).shortOpp
def opponent (p : Fin 6) (i : ℕ) (isLong : Bool) : ℝ := -(magnitude (opponentIndex p i isLong):ℝ)
def alpha (p : Fin 6) (i : ℕ) (isLong : Bool) : ℝ :=
  1/((i+magnitude (opponentIndex p i isLong)-1:ℕ):ℝ)
def witness (p : Fin 6) (h : ℕ) (isLong : Bool) : CapWitness :=
  capWitness momentLogs opponents[h]!.d (layerData p).left h (policy (layerData p) h isLong) isLong
def cap (p : Fin 6) (i : ℕ) (isLong : Bool) : ℝ := (witness p (opponentIndex p i isLong) isLong).cost/Q

def shortTime (p : Fin 6) (i : ℕ) : ℝ := (1/2+short p i)/d i
def longTime (p : Fin 6) (i : ℕ) : ℝ := max (shortTime p i) (2*shortTime p i-6/5)

def discrepancy (p : Fin 6) (i : ℕ) (isLong : Bool) : ℝ :=
  psi i+alpha p i isLong*psi (opponent p i isLong)-(1+alpha p i isLong)*psi ((i:ℝ)-1)

theorem d_pos_and_le_decay {i : ℕ} (hi : i ≤ 192) : 0 < d i ∧ d i ≤ decay i := by
  let j : Fin 193 := ⟨i,by omega⟩
  refine ⟨div_pos (by exact_mod_cast (lawGrid_valid j).1) (by norm_num [Q]), ?_⟩
  exact (lawGrid_enclosures j).2.2

private theorem units (X : ℕ) : ((X*billionth:ℕ):ℝ)/Q = (X:ℝ)/1000000000 := by
  push_cast
  norm_num [billionth,Q]
  ring

private theorem laggedLongCut_real (S : ℕ) {d : ℕ} (hd : 0 < d) :
    ((laggedLongCut S d:ℕ):ℝ)/(1000*(d:ℝ)) =
      max ((1/2+(S:ℝ)/Q)/((d:ℝ)/Q)) (2*((1/2+(S:ℝ)/Q)/((d:ℝ)/Q))-6/5) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hQ : (0:ℝ) < Q := by norm_num [Q]
  let b := (1/2+(S:ℝ)/Q)/((d:ℝ)/Q)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hhalf : (↑(Q/2:ℕ):ℝ) = (Q:ℝ)/2 := by norm_num [Q]
  let a := Q/2+S
  have he : ((2000*a:ℕ):ℝ)/(1000*(d:ℝ))-((1200*d:ℕ):ℝ)/(1000*(d:ℝ)) = 2*b-6/5 := by
    dsimp only [b,a]
    push_cast
    rw [hhalf]
    field_simp [hd'.ne',hQ.ne']
    ring
  unfold laggedLongCut
  rw [Nat.cast_max,← max_div_div_right (by positivity : 0 ≤ 1000*(d:ℝ)),cutShort_real S hd]
  change max b (((2000*a-1200*d:ℕ):ℝ)/(1000*(d:ℝ))) = max b (2*b-6/5)
  by_cases h : 1200*d ≤ 2000*a
  · rw [Nat.cast_sub h,sub_div,he]
  · have hnat : 2000*a ≤ 1200*d := (Nat.lt_of_not_ge h).le
    have hcast : ((2000*a:ℕ):ℝ) ≤ ((1200*d:ℕ):ℝ) := by exact_mod_cast hnat
    have hneg := div_le_div_of_nonneg_right hcast (show 0 ≤ 1000*(d:ℝ) by positivity)
    rw [Nat.sub_eq_zero_of_le hnat,Nat.cast_zero,zero_div,max_eq_left hb]
    exact (max_eq_left (show 2*b-6/5 ≤ b by linarith only [he,hneg,hb])).symm

theorem stageBase (p : Fin 6) :
    (91/10000:ℝ)*shortTime p 0 < short p 0 ∧ (91/10000:ℝ)*longTime p 0 < long p 0 := by
  let s := (stageData p 0).short*billionth
  let y := (stageData p 0).long*billionth
  let δ := lawGrid[0]!.d
  have h := (layerData_valid p).2.2 (0:Fin 193)
  have hn : 0 < δ ∧ (stageData p 0).shortOpp = 3 ∧ (stageData p 0).longOpp = 3 ∧
      eta*cutShort s < 1000*δ*s ∧ eta*laggedLongCut s δ < 1000*δ*y := by
    simpa only [stageCheck,Fin.val_zero,ite_true,Bool.and_eq_true,decide_eq_true_eq,
      and_assoc,s,y,δ,stageData] using h
  have hδ : (0:ℝ) < δ := by exact_mod_cast hn.1
  have hQ : (0:ℝ) < Q := by norm_num [Q]
  have heta : (eta:ℝ)/Q = 91/10000 := by norm_num [Q]
  have hrs {c X : ℕ} (hc : eta*c < 1000*δ*X) :
      ((eta:ℝ)/Q)*((c:ℝ)/(1000*(δ:ℝ))) < (X:ℝ)/Q := by
    have h' : (eta:ℝ)*(c:ℝ) < 1000*(δ:ℝ)*(X:ℝ) := by exact_mod_cast hc
    apply (mul_lt_mul_iff_of_pos_right (show 0 < (Q:ℝ)*(1000*(δ:ℝ)) by positivity)).mp
    convert h' using 1 <;> field_simp [hQ.ne',hδ.ne'] <;> ring
  constructor
  · simpa only [cutShort_real s hn.1,heta,units,s,δ,shortTime,short,d] using hrs hn.2.2.2.1
  · simpa only [laggedLongCut_real s hn.1,heta,units,s,y,δ,longTime,shortTime,short,long,d]
      using hrs hn.2.2.2.2

private theorem checkedStep (p : Fin 6) {i : ℕ} (hi : i ≤ 192) (hi₀ : 0 < i) (isLong : Bool) :
    let h := opponentIndex p i isLong
    let δ := lawGrid[i]!.d
    let S := (stageData p i).short*billionth
    0 < δ ∧ h < 4 ∧ 1 < i+magnitude h ∧
      checkDirection i h
        ((if isLong then (stageData p i).long else (stageData p i).short)*billionth)
        ((if isLong then (stageData p (i-1)).long else (stageData p (i-1)).short)*billionth)
        (witness p h isLong).cost (if isLong then laggedLongCut S δ else cutShort S) δ
        lawGrid[i]! lawGrid[i-1]! opponents[h]! = true := by
  have h := (layerData_valid p).2.2 ⟨i,by omega⟩
  simp only [stageCheck,ite_eq_right hi₀.ne',Bool.and_eq_true,decide_eq_true_eq] at h
  cases isLong <;> simp only [opponentIndex,Bool.false_eq_true,ite_false,ite_true,stageData,witness]
  · exact ⟨h.1,h.2.1.1.1.1.1,h.2.1.1.1.2,h.2.1.2⟩
  · exact ⟨h.1,h.2.1.1.1.1.2,h.2.1.1.2,h.2.2⟩

theorem opponentIndex_lt (p : Fin 6) {i : ℕ} (hi : i ≤ 192) (hi₀ : 0 < i) (isLong : Bool) :
    opponentIndex p i isLong < 4 := (checkedStep p hi hi₀ isLong).2.1

private theorem checkDirection_psi {i h X old cap cut δ : ℕ} {cur prev opp : Law}
    (hδ : 0 < δ) (hc : checkDirection i h X old cap cut δ cur prev opp = true)
    (hcur : psi (i:ℝ)+1 ≤ (cur.psiHi:ℝ)/Q)
    (hprev : (prev.psiLo:ℝ)/Q ≤ psi ((i:ℝ)-1)+1)
    (hopp : psi (-(magnitude h:ℝ))+1 ≤ (opp.psiHi:ℝ)/Q) :
    let k := i+magnitude h-1
    let a := 1/(k:ℝ)
    let c := psi (i:ℝ)+a*psi (-(magnitude h:ℝ))-(1+a)*psi ((i:ℝ)-1)
    (1+a)*((old:ℝ)/Q)+a*((cap:ℝ)/Q)+c*((cut:ℝ)/(1000*(δ:ℝ))) < (X:ℝ)/Q := by
  let k := i+magnitude h-1
  let a := 1/(k:ℝ)
  let c := psi (i:ℝ)+a*psi (-(magnitude h:ℝ))-(1+a)*psi ((i:ℝ)-1)
  let hi := k*cur.psiHi+opp.psiHi
  let lo := (k+1)*prev.psiLo
  obtain ⟨hk,hlo,hrec⟩ := checkDirection_sound hδ hc
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hka : (k:ℝ)*a = 1 := by dsimp only [a]; field_simp
  have hka' : (k:ℝ)*(1+a) = (k:ℝ)+1 := by rw [mul_add,mul_one,hka]
  have h₁ := mul_le_mul_of_nonneg_left hcur hk'.le
  have h₂ := mul_le_mul_of_nonneg_left hprev (by positivity : 0 ≤ (k:ℝ)+1)
  have hsc : (k:ℝ)*c ≤ ((hi-lo:ℕ):ℝ)/Q := by
    calc
      _ = (k:ℝ)*(psi (i:ℝ)+1)+(psi (-(magnitude h:ℝ))+1)-
          ((k:ℝ)+1)*(psi ((i:ℝ)-1)+1) := by
        simp only [c,mul_sub,mul_add,← mul_assoc,hka,hka',one_mul]
        ring
      _ ≤ (k:ℝ)*((cur.psiHi:ℝ)/Q)+(opp.psiHi:ℝ)/Q-((k:ℝ)+1)*((prev.psiLo:ℝ)/Q) :=
        by linarith only [h₁,h₂,hopp]
      _ = _ := by rw [Nat.cast_sub (show lo ≤ hi from hlo.le)]; dsimp only [hi,lo]; push_cast; ring
  have hce : c ≤ ((hi-lo:ℕ):ℝ)/((k:ℝ)*Q) := by
    rw [mul_comm (k:ℝ) c] at hsc
    rw [mul_comm (k:ℝ) (Q:ℝ),div_mul_eq_div_div]
    exact (le_div_iff₀ hk').mpr hsc
  have ht := mul_le_mul_of_nonneg_right hce (by positivity : 0 ≤ (cut:ℝ)/(1000*(δ:ℝ)))
  exact (add_le_add (le_refl _) ht).trans_lt hrec

theorem stageStep (p : Fin 6) {i : ℕ} (hi : i ≤ 192) (hi₀ : 0 < i) (isLong : Bool) :
    0 < alpha p i isLong ∧
    (i:ℝ)+alpha p i isLong*opponent p i isLong = (1+alpha p i isLong)*((i:ℝ)-1) ∧
    (1+alpha p i isLong)*(if isLong then long p (i-1) else short p (i-1)) +
      alpha p i isLong*cap p i isLong + discrepancy p i isLong*(if isLong then longTime p i else shortTime p i) <
      (if isLong then long p i else short p i) := by
  let h := opponentIndex p i isLong
  have hc := checkedStep p hi hi₀ isLong
  have hh : 1 < i+magnitude h := hc.2.2.1
  have hk : 0 < i+magnitude h-1 := by omega
  have hz : (0:ℝ) < ((i+magnitude h-1:ℕ):ℝ) := by exact_mod_cast hk
  refine ⟨one_div_pos.mpr hz,?_,?_⟩
  · change (i:ℝ)+(1/((i+magnitude h-1:ℕ):ℝ))*(-(magnitude h:ℝ)) =
      (1+1/((i+magnitude h-1:ℕ):ℝ))*((i:ℝ)-1)
    rw [Nat.cast_sub (show 1 ≤ i+magnitude h by omega)]
    push_cast
    have hn : (i:ℝ)+(magnitude h:ℝ)-1 ≠ 0 := by
      rw [Nat.cast_sub (show 1 ≤ i+magnitude h by omega)] at hz
      push_cast at hz
      exact hz.ne'
    field_simp [hn]
    ring
  · let u : Fin 193 := ⟨i,by omega⟩
    let v : Fin 193 := ⟨i-1,by omega⟩
    let j : Fin 4 := ⟨h,hc.2.1⟩
    have hcur' := (lawGrid_enclosures u).2.1
    change psi (i:ℝ) ≤ (lawGrid[i]!.psiHi:ℝ)/Q-1 at hcur'
    have hcur : psi (i:ℝ)+1 ≤ (lawGrid[i]!.psiHi:ℝ)/Q := by linarith only [hcur']
    have hprev' := (lawGrid_enclosures v).1
    change (lawGrid[i-1]!.psiLo:ℝ)/Q-1 ≤ psi ((i-1:ℕ):ℝ) at hprev'
    rw [Nat.cast_sub (show 1 ≤ i by omega),Nat.cast_one] at hprev'
    have hprev : (lawGrid[i-1]!.psiLo:ℝ)/Q ≤ psi ((i:ℝ)-1)+1 := by linarith only [hprev']
    have hopp' := (opponent_enclosures j).2.1
    have hopp : psi (-(magnitude h:ℝ))+1 ≤ (opponents[h]!.psiHi:ℝ)/Q := by
      change psi (-(magnitude h:ℝ)) ≤ (opponents[h]!.psiHi:ℝ)/Q-1 at hopp'
      linarith only [hopp']
    have hrec := checkDirection_psi hc.1 hc.2.2.2 hcur hprev hopp
    cases isLong <;>
      simpa only [Bool.false_eq_true,ite_false,ite_true,units,alpha,cap,discrepancy,opponent,
        short,long,shortTime,longTime,d,cutShort_real _ hc.1,laggedLongCut_real _ hc.1] using hrec

end Favard.LaggedSchedule
