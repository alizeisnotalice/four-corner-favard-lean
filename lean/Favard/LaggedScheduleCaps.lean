import Favard.LaggedScheduleSound
import Favard.BalancedHistoryLineCap

/-! The accepted opposing policies supply affine moment lines and their real
crossing times for both short and unrestricted runs. -/

noncomputable section
namespace Favard.LaggedSchedule
open BalancedSchedule

private theorem checkedCap (p : Fin 6) (h : Fin 4) (isLong : Bool) :
    let code := policy (layerData p) h.val isLong
    let w := witness p h.val isLong
    let δ := opponents[h.val]!.d
    (layerData p).left ≤ 1000000 ∧ (code = 0 ∨ (4 ≤ code ∧ code ≤ 12 ∧ h.val < 3)) ∧
    Q*Q ≤ 2*w.a*Q+2*(w.v+δ)*w.time ∧
    (isLong = true → 1000*(Q*Q+nu h.val*w.time) ≤
      2000*(w.a*Q+w.v*w.time)+1200*(δ+nu h.val)*Q+1000*δ*w.time) ∧
    w.a*Q+w.v*w.time ≤ w.cost*Q := by
  have hc := (layerData_valid p).2.1 h
  cases isLong with
  | false =>
    have h := hc.1
    simp only [capCheck,Bool.and_eq_true,Bool.or_eq_true_iff,Bool.not_false,Bool.true_or,
      decide_eq_true_eq,and_assoc,true_and] at h
    obtain ⟨_,_,hle,hcode,_,hs,hcost⟩ := h
    exact ⟨hle,hcode,hs,fun h => Bool.noConfusion h,hcost⟩
  | true =>
    have h := hc.2
    simp only [capCheck,Bool.and_eq_true,Bool.or_eq_true_iff,Bool.not_true,Bool.false_or,
      decide_eq_true_eq,and_assoc] at h
    obtain ⟨_,_,hle,hcode,_,hs,hl,hcost⟩ := h
    exact ⟨hle,hcode,hs,fun _ => hl,hcost⟩

theorem witness_crossings (p : Fin 6) (h : Fin 4) (isLong : Bool) :
    let w := witness p h.val isLong
    let δ := (opponents[h.val]!.d:ℝ)/Q
    let ν := (nu h.val:ℝ)/Q
    let t := (w.time:ℝ)/Q
    let v := (w.v:ℝ)/Q
    let a := (w.a:ℝ)/Q
    0 < ν ∧ ν < δ ∧ δ ≤ decay (-(magnitude h.val:ℝ)) ∧
    1/2-δ*t ≤ a+v*t ∧
    (isLong = true → (1-(δ+ν)*(6/5)-(δ-ν)*t)/2 ≤ a+v*t) ∧
    a+v*t ≤ (w.cost:ℝ)/Q := by
  let w := witness p h.val isLong
  let δ := opponents[h.val]!.d
  let n := nu h.val
  have hQ : (0:ℝ) < Q := by norm_num [Q]
  obtain ⟨_,_,hshort,hlong,hcost⟩ := checkedCap p h isLong
  have hs : (Q:ℝ)*(Q:ℝ) ≤ 2*(w.a:ℝ)*Q+2*((w.v:ℝ)+δ)*w.time := by exact_mod_cast hshort
  have hc : (w.a:ℝ)*Q+(w.v:ℝ)*w.time ≤ (w.cost:ℝ)*Q := by exact_mod_cast hcost
  have hnu := opponents_valid h
  refine ⟨div_pos (by exact_mod_cast hnu.1) hQ,
    div_lt_div_of_pos_right (by exact_mod_cast hnu.2.1) hQ, (opponent_enclosures h).2.2, ?_, ?_, ?_⟩
  · apply (mul_le_mul_iff_of_pos_right (show 0 < 2*(Q:ℝ)^2 by positivity)).mp
    change (1/2-((δ:ℝ)/Q)*((w.time:ℝ)/Q))*(2*(Q:ℝ)^2) ≤
      ((w.a:ℝ)/Q+((w.v:ℝ)/Q)*((w.time:ℝ)/Q))*(2*(Q:ℝ)^2)
    field_simp [hQ.ne']
    linarith only [hs]
  · intro hside
    have hl : 1000*((Q:ℝ)*Q+(n:ℝ)*w.time) ≤
        2000*((w.a:ℝ)*Q+(w.v:ℝ)*w.time)+1200*((δ:ℝ)+n)*Q+1000*(δ:ℝ)*w.time :=
      by exact_mod_cast hlong hside
    apply (mul_le_mul_iff_of_pos_right (show 0 < 2000*(Q:ℝ)^2 by positivity)).mp
    change ((1-((δ:ℝ)/Q+(n:ℝ)/Q)*(6/5)-((δ:ℝ)/Q-(n:ℝ)/Q)*((w.time:ℝ)/Q))/2)*
        (2000*(Q:ℝ)^2) ≤ ((w.a:ℝ)/Q+((w.v:ℝ)/Q)*((w.time:ℝ)/Q))*(2000*(Q:ℝ)^2)
    field_simp [hQ.ne']
    linarith only [hl]
  · apply (mul_le_mul_iff_of_pos_right (show 0 < (Q:ℝ)^2 by positivity)).mp
    change ((w.a:ℝ)/Q+((w.v:ℝ)/Q)*((w.time:ℝ)/Q))*((Q:ℝ)^2) ≤
      ((w.cost:ℝ)/Q)*((Q:ℝ)^2)
    field_simp [hQ.ne']
    linarith only [hc]

private theorem ceil_mesh {N r : ℕ} (hr : 0 < r) :
    (N:ℝ)/(r:ℝ)/Q ≤ (ceilDiv N r:ℝ)/Q := by
  apply div_le_div_of_nonneg_right _ (by norm_num [Q])
  apply (div_le_iff₀ (show (0:ℝ)<r by exact_mod_cast hr)).mpr
  exact_mod_cast le_ceilDiv_mul (n:=N) hr

/-- Each selected policy is the deterministic upper line or the archived
spatial positive moment line at its actual moment order. -/
theorem witness_policy_real (p : Fin 6) (h : Fin 4) (isLong : Bool) :
    let code := policy (layerData p) h.val isLong
    let w := witness p h.val isLong
    (code = 0 ∧ w.a = 0 ∧ w.v = nu h.val) ∨
    (h.val < 3 ∧ 4 ≤ code ∧ code ≤ 12 ∧
      (1-((layerData p).left:ℝ)/1000000)/(code:ℝ) ≤ (w.a:ℝ)/Q ∧
      Real.log (((momentMillionths[h.val]!)[code-4]! : ℝ)/1000000)/(code:ℝ) ≤ (w.v:ℝ)/Q) := by
  let left := (layerData p).left
  let code := policy (layerData p) h.val isLong
  let w := witness p h.val isLong
  obtain ⟨hle,hvalid,_⟩ := checkedCap p h isLong
  change code = 0 ∨ (4 ≤ code ∧ code ≤ 12 ∧ h.val < 3) at hvalid
  rcases hvalid with hzero | ⟨hlo,hhi,hidx⟩
  · have hp : policy (layerData p) h.val isLong = 0 := hzero
    exact Or.inl ⟨hzero,by simp [witness,capWitness,hp],by simp [witness,capWitness,hp]⟩
  have hcode : code ≠ 0 := by omega
  have hcode₀ : 0 < code := by omega
  have hr' : (0:ℝ) < code := by exact_mod_cast hcode₀
  have ha : w.a = ceilDiv ((1000000-left)*millionth) code := by
    change (if code = 0 then 0 else ceilDiv ((1000000-left)*millionth) code) = _
    exact ite_eq_right hcode
  have hv : w.v = ceilDiv ((momentLogs[h.val]!)[code-4]!) code := by
    change (if code = 0 then nu h.val else ceilDiv ((momentLogs[h.val]!)[code-4]!) code) = _
    exact ite_eq_right hcode
  refine Or.inr ⟨hidx,hlo,hhi,?_,?_⟩
  · have hmesh := ceil_mesh (N:=(1000000-left)*millionth) hcode₀
    change left ≤ 1000000 at hle
    push_cast [Nat.cast_sub hle] at hmesh
    have he : (1-(left:ℝ)/1000000)/(code:ℝ) =
        ((1000000-(left:ℝ))*(millionth:ℝ))/(code:ℝ)/Q := by
      norm_num [millionth,Q]
      ring
    rw [he]
    change _ ≤ (w.a:ℝ)/Q
    rw [ha]
    exact hmesh
  · let id : Fin 3 := ⟨h.val,hidx⟩
    let j : Fin 9 := ⟨code-4,by omega⟩
    have hlog := momentLog_bound id j
    change Real.log (((momentMillionths[h.val]!)[code-4]! : ℝ)/1000000) ≤
      ((momentLogs[h.val]!)[code-4]! : ℝ)/Q at hlog
    calc
      _ ≤ (((momentLogs[h.val]!)[code-4]! : ℝ)/Q)/(code:ℝ) := div_le_div_of_nonneg_right hlog hr'.le
      _ = (((momentLogs[h.val]!)[code-4]! : ℝ)/(code:ℝ))/Q := by ring
      _ ≤ _ := by
        change _ ≤ (w.v:ℝ)/Q
        rw [hv]
        exact ceil_mesh hcode₀

end Favard.LaggedSchedule
