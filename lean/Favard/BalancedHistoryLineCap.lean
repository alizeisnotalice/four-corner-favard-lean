import Favard.BalancedHistoryCheck

/-! Soundness of the rounded common crossing used in the schedule table. -/
namespace Favard.BalancedSchedule

theorem le_ceilDiv_mul {n d : Nat} (hd : 0 < d) : n ≤ ceilDiv n d * d := by
  unfold ceilDiv
  have h₁ := Nat.mod_lt (n+d-1) hd
  have h₂ := Nat.mod_add_div (n+d-1) d
  rw [Nat.mul_comm d] at h₂
  omega

theorem rounded_line_short {a v d t : Nat} (hd : 0 < d) (ha : 2*a < Q)
    (ht : ceilDiv ((Q/2-a)*Q) (v+d) ≤ t) :
    1/2-((d:ℝ)/Q)*((t:ℝ)/Q) ≤ (a:ℝ)/Q+((v:ℝ)/Q)*((t:ℝ)/Q) := by
  have ha' : a ≤ Q/2 := by omega
  have hstep := (le_ceilDiv_mul (n := (Q/2-a)*Q) (by omega : 0 < v+d)).trans
    (Nat.mul_le_mul_right (v+d) ht)
  have hcast : ((Q:ℝ)/2-(a:ℝ))*(Q:ℝ) ≤ (t:ℝ)*((v:ℝ)+d) := by
    have h := (show (((Q/2-a:Nat):ℝ))*(Q:ℝ) ≤ (t:ℝ)*((v:ℝ)+d) by exact_mod_cast hstep)
    rw [Nat.cast_sub ha'] at h
    norm_num [Q] at h ⊢
    exact h
  have hQ : (0:ℝ)<Q := by norm_num [Q]
  have h₁ : (1/2-((d:ℝ)/Q)*((t:ℝ)/Q))*(Q:ℝ)^2 =
      (Q:ℝ)^2/2-(d:ℝ)*t := by field_simp
  have h₂ : ((a:ℝ)/Q+((v:ℝ)/Q)*((t:ℝ)/Q))*(Q:ℝ)^2 =
      (a:ℝ)*Q+(v:ℝ)*t := by field_simp
  apply (mul_le_mul_iff_of_pos_right (show 0 < (Q:ℝ)^2 by positivity)).mp
  rw [h₁,h₂]
  linarith only [hcast]

theorem rounded_line_long {a v d nu t : Nat} (hnu : nu < d)
    (ht : ceilDiv ((1000*Q-1033*(d+nu)-2000*a)*Q) (1000*(2*v+d-nu)) ≤ t) :
    (1-((d:ℝ)/Q+(nu:ℝ)/Q)*(1033/1000:ℝ)-
      ((d:ℝ)/Q-(nu:ℝ)/Q)*((t:ℝ)/Q))/2 ≤
        (a:ℝ)/Q+((v:ℝ)/Q)*((t:ℝ)/Q) := by
  have hden : 0 < 1000*(2*v+d-nu) := by omega
  have ht' := (le_ceilDiv_mul (n:=(1000*Q-1033*(d+nu)-2000*a)*Q) hden).trans
    (Nat.mul_le_mul_right _ ht)
  have hnum : (1000*Q-1033*(d+nu)-2000*a)*Q = (1000*Q*Q-1033*(d+nu)*Q)-2000*a*Q := by
    simp only [Nat.sub_mul]
  rw [hnum] at ht'
  have hnat : 1000*Q*Q ≤ t*(1000*(2*v+d-nu))+2000*a*Q+1033*(d+nu)*Q := by omega
  have hcast : 1000*(Q:ℝ)*(Q:ℝ) ≤ (t:ℝ)*(1000*(2*(v:ℝ)+(d:ℝ)-(nu:ℝ)))+
      2000*(a:ℝ)*(Q:ℝ)+1033*((d:ℝ)+(nu:ℝ))*(Q:ℝ) := by
    have h : 1000*(Q:ℝ)*(Q:ℝ) ≤ (t:ℝ)*(1000*((2*v+d-nu:Nat):ℝ))+
        2000*(a:ℝ)*(Q:ℝ)+1033*((d:ℝ)+(nu:ℝ))*(Q:ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (show nu ≤ 2*v+d by omega)] at h
    push_cast at h
    exact h
  have hQ : (0:ℝ)<Q := by norm_num [Q]
  have h₁ : (1-((d:ℝ)/(Q:ℝ)+(nu:ℝ)/(Q:ℝ))*(1033/1000:ℝ)-
      ((d:ℝ)/(Q:ℝ)-(nu:ℝ)/(Q:ℝ))*((t:ℝ)/(Q:ℝ)))/2 * (2000*(Q:ℝ)^2) =
      1000*(Q:ℝ)^2 - 1033*((d:ℝ)+(nu:ℝ))*(Q:ℝ)-1000*((d:ℝ)-(nu:ℝ))*t := by
    field_simp
    ring
  have h₂ : ((a:ℝ)/(Q:ℝ)+((v:ℝ)/(Q:ℝ))*((t:ℝ)/(Q:ℝ)))*(2000*(Q:ℝ)^2) =
      2000*(a:ℝ)*(Q:ℝ)+2000*(v:ℝ)*t := by
    field_simp
  apply (mul_le_mul_iff_of_pos_right (show 0 < 2000*(Q:ℝ)^2 by positivity)).mp
  rw [h₁,h₂]
  linarith only [hcast]

theorem rounded_line_cost (a v t : Nat) :
    (a:ℝ)/Q+((v:ℝ)/Q)*((t:ℝ)/Q) ≤ ((a+ceilDiv (v*t) Q:Nat):ℝ)/Q := by
  have hstep := le_ceilDiv_mul (n := v*t) (by norm_num [Q] : 0 < Q)
  have hcast : (v:ℝ)*(t:ℝ) ≤ (ceilDiv (v*t) Q:ℝ)*(Q:ℝ) := by exact_mod_cast hstep
  have hQ : (0:ℝ) < Q := by norm_num [Q]
  apply (mul_le_mul_iff_of_pos_right (show 0 < (Q:ℝ)^2 by positivity)).mp
  push_cast
  have h₁ : ((a:ℝ)/Q+((v:ℝ)/Q)*((t:ℝ)/Q))*(Q:ℝ)^2 =
      (a:ℝ)*Q+(v:ℝ)*t := by field_simp
  have h₂ : ((a:ℝ)+(ceilDiv (v*t) Q:ℝ))/Q*(Q:ℝ)^2 =
      (a:ℝ)*Q+(ceilDiv (v*t) Q:ℝ)*Q := by field_simp
  rw [h₁,h₂]
  linarith only [hcast]

end Favard.BalancedSchedule
