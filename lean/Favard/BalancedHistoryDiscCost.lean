import Favard.BalancedHistoryStageSound
import Favard.BalancedHistoryTransfer

/-! Interpreting an archived strict recurrence with the actual tilted law. -/
noncomputable section
namespace Favard.BalancedSchedule

theorem checkedDirection_actual {i h X old cap cut d : Nat} {current previous opposing : Law}
    (hd : 0 < d) (hc : checkDirection i h X old cap cut d current previous opposing = true)
    (hcur : tiltPsi i+1 ≤ (current.psiHi:ℝ)/Q)
    (hprv : (previous.psiLo:ℝ)/Q ≤ tiltPsi ((i:ℤ)-1)+1)
    (hopp : tiltPsi (-(magnitude h:ℤ))+1 ≤ (opposing.psiHi:ℝ)/Q)
    {v t : ℝ} (hv : v ≤ (cap:ℝ)/Q) (ht : 0 ≤ t) (ht' : t ≤ (cut:ℝ)/(1000*(d:ℝ))) :
    let k := i+magnitude h-1
    let a := 1/(k:ℝ)
    let c := tiltPsi i+a*tiltPsi (-(magnitude h:ℤ))-(1+a)*tiltPsi ((i:ℤ)-1)
    (1+a)*((old:ℝ)/Q)+a*v+c*t < (X:ℝ)/Q := by
  let k := i+magnitude h-1
  let a := 1/(k:ℝ)
  let c := tiltPsi i+a*tiltPsi (-(magnitude h:ℤ))-(1+a)*tiltPsi ((i:ℤ)-1)
  let hi := k*current.psiHi+opposing.psiHi
  let lo := (k+1)*previous.psiLo
  obtain ⟨hk,hlo,hrec⟩ := checkDirection_sound hd hc
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hQ : (0:ℝ)<Q := by norm_num [Q]
  have hka : (k:ℝ)*a = 1 := by dsimp only [a]; field_simp
  have hka' : (k:ℝ)*(1+a) = (k:ℝ)+1 := by rw [mul_add,mul_one,hka]
  have h₁ := mul_le_mul_of_nonneg_left hcur hk'.le
  have h₂ := mul_le_mul_of_nonneg_left hprv (by positivity : 0 ≤ (k:ℝ)+1)
  have hsc : (k:ℝ)*c ≤ ((hi-lo:Nat):ℝ)/Q := by
    calc
      _ = (k:ℝ)*(tiltPsi i+1)+(tiltPsi (-(magnitude h:ℤ))+1)-
          ((k:ℝ)+1)*(tiltPsi ((i:ℤ)-1)+1) := by
        simp only [c,mul_sub,mul_add,←mul_assoc,hka,hka',one_mul]
        ring
      _ ≤ (k:ℝ)*((current.psiHi:ℝ)/Q)+(opposing.psiHi:ℝ)/Q-
          ((k:ℝ)+1)*((previous.psiLo:ℝ)/Q) := by
        linarith only [h₁,h₂,hopp]
      _ = _ := by
        rw [Nat.cast_sub (show lo ≤ hi from hlo.le)]
        dsimp only [hi,lo]
        push_cast
        ring
  have hce : c ≤ ((hi-lo:Nat):ℝ)/((k:ℝ)*Q) := by
    rw [mul_comm (k:ℝ) c] at hsc
    rw [mul_comm (k:ℝ) (Q:ℝ), div_mul_eq_div_div]
    exact (le_div_iff₀ hk').mpr hsc
  have hcn : 0 ≤ ((hi-lo:Nat):ℝ)/((k:ℝ)*Q) := by positivity
  have hct := (mul_le_mul_of_nonneg_right hce ht).trans (mul_le_mul_of_nonneg_left ht' hcn)
  have hva := mul_le_mul_of_nonneg_left hv (one_div_nonneg.mpr hk'.le)
  exact (add_le_add (add_le_add_right hva _) hct).trans_lt hrec

theorem cutShort_real (S : Nat) {d : Nat} (hd : 0 < d) :
    ((cutShort S:Nat):ℝ)/(1000*(d:ℝ)) = (1/2+(S:ℝ)/Q)/((d:ℝ)/Q) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hQ : (0:ℝ)<Q := by norm_num [Q]
  have hhalf : (↑(Q/2:Nat):ℝ) = (Q:ℝ)/2 := by norm_num [Q]
  unfold cutShort
  push_cast
  rw [hhalf]
  field_simp [hd'.ne',hQ.ne'] <;> ring

theorem cutLong_real (S : Nat) {d : Nat} (hd : 0 < d) :
    ((cutLong S d:Nat):ℝ)/(1000*(d:ℝ)) =
      max ((1/2+(S:ℝ)/Q)/((d:ℝ)/Q)) (2*((1/2+(S:ℝ)/Q)/((d:ℝ)/Q))-1033/1000) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hQ : (0:ℝ)<Q := by norm_num [Q]
  let b := (1/2+(S:ℝ)/Q)/((d:ℝ)/Q)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hhalf : (↑(Q/2:Nat):ℝ) = (Q:ℝ)/2 := by norm_num [Q]
  let a := Q/2+S
  have he : ((2000*a:Nat):ℝ)/(1000*(d:ℝ))-((1033*d:Nat):ℝ)/(1000*(d:ℝ)) = 2*b-1033/1000 := by
    dsimp only [b,a]
    push_cast
    rw [hhalf]
    field_simp [hd'.ne',hQ.ne'] <;> ring
  unfold cutLong
  rw [Nat.cast_max,←max_div_div_right (by positivity : 0 ≤ 1000*(d:ℝ)),cutShort_real S hd]
  change max b (((2000*a-1033*d:Nat):ℝ)/(1000*(d:ℝ))) = max b (2*b-1033/1000)
  by_cases h : 1033*d ≤ 2000*a
  · rw [Nat.cast_sub h,sub_div,he]
  · have hnat : 2000*a ≤ 1033*d := (Nat.lt_of_not_ge h).le
    have hcast : ((2000*a:Nat):ℝ) ≤ ((1033*d:Nat):ℝ) := by exact_mod_cast hnat
    have hneg := div_le_div_of_nonneg_right hcast (show 0 ≤ 1000*(d:ℝ) by positivity)
    rw [Nat.sub_eq_zero_of_le hnat,Nat.cast_zero,zero_div,max_eq_left hb]
    exact (max_eq_left (show 2*b-1033/1000 ≤ b by linarith only [he,hneg,hb])).symm

/-- Both checked base-stage inequalities for the flat law. -/
theorem zeroStage_sound {z : Zone} {st : Stage} {current prev : Law} {op : Array Law}
    {caps : Array (Nat × Nat)} {S₀ Y₀ : Nat} (hd : 0 < current.d)
    (h : stageTest op caps z 0 prev S₀ Y₀ current st = true) :
    let S := (st.short:ℝ)/1000000000
    let Y := (st.long:ℝ)/1000000000
    let b := (1/2+S)/((current.d:ℝ)/Q)
    ((z.eta:ℝ)/Q)*b < S ∧ ((z.eta:ℝ)/Q)*max b (2*b-1033/1000) < Y := by
  let Sn := st.short*billionth
  let Yn := st.long*billionth
  have h₀ : ((st.shortOpp = 3 ∧ st.longOpp = 3) ∧
      z.eta*cutShort Sn < 1000*current.d*Sn) ∧
      z.eta*cutLong Sn current.d < 1000*current.d*Yn := by
    simpa [stageTest,Sn,Yn] using h
  have hQ : (0:ℝ)<Q := by norm_num [Q]
  have hd' : (0:ℝ)<current.d := by exact_mod_cast hd
  have hS : (Sn:ℝ)/Q = (st.short:ℝ)/1000000000 := by simp [Sn,billionth,Q] <;> ring
  have hY : (Yn:ℝ)/Q = (st.long:ℝ)/1000000000 := by simp [Yn,billionth,Q] <;> ring
  have hscaled {cut X : Nat} (hcheck : z.eta*cut < 1000*current.d*X) :
      ((z.eta:ℝ)/Q)*((cut:ℝ)/(1000*(current.d:ℝ))) < (X:ℝ)/Q := by
    have h' : (z.eta:ℝ)*(cut:ℝ) < 1000*(current.d:ℝ)*(X:ℝ) := by exact_mod_cast hcheck
    apply (mul_lt_mul_iff_of_pos_right (show 0 < (Q:ℝ)*(1000*(current.d:ℝ)) by positivity)).mp
    convert h' using 1 <;> field_simp [hQ.ne',hd'.ne'] <;> ring
  constructor
  · simpa only [cutShort_real Sn hd,hS] using hscaled h₀.1.2
  · simpa only [cutLong_real Sn hd,hS,hY] using hscaled h₀.2

end Favard.BalancedSchedule
