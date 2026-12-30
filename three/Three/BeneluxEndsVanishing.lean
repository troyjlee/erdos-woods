import Three.BeneluxEndsRemainders

/-! # The difference quotient cannot vanish -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Ninth

theorem den_pos {Z s : ℤ} (high : 1000000≤Z) (lo : 1155≤s) : 0<den Z s := by
  have z : 0<Z := by omega
  have p : 0<s := by omega
  have m : 0<Z-1 := by omega
  unfold den
  positivity

private theorem vanish {Z s P : ℤ} (high : 1000000≤Z) (large : 100*Z≤s)
    (p : P*den Z s=pNum Z s) : P=0 := by
  have q := den_pos (s:=s) high (by omega)
  have e : -den Z s<pNum Z s ∧ pNum Z s<den Z s := by
    let u := s-100*Z
    let v := Z-1000000
    have hu : 0≤u := by unfold u;omega
    have hv : 0≤v := by unfold v;omega
    unfold den pNum
    rw [show s=u+100*Z by unfold u;ring,show Z=v+1000000 by unfold v;ring]
    constructor <;> apply sub_pos.mp <;> ring_nf <;> positivity
  rcases lt_trichotomy P 0 with a|a|a
  · linarith only [e.1,p,mul_le_mul_of_nonneg_right (show P≤-1 by omega) q.le]
  · exact a
  linarith only [e.2,p,mul_le_mul_of_nonneg_right (show 1≤P by omega) q.le]

private theorem bounds {Z s : ℤ} (high : 1000000≤Z) (large : 100*Z≤s)
    (p : pNum Z s=0) : 75*Z^2<1000*s ∧ 1000*s<85*Z^2 := by
  have z : 0<Z := by omega
  have t : 0<s := by omega
  unfold pNum at p
  have y := mul_le_mul_of_nonneg_right high (show 0≤s*Z^2 by positivity)
  have w := mul_le_mul_of_nonneg_right high (show 0≤s*Z by positivity)
  have e := mul_le_mul_of_nonneg_right high t.le
  constructor
  · by_contra! bad
    have a := mul_le_mul_of_nonneg_right bad (show 0≤s*(4+1020*Z) by positivity)
    linarith only [a,p,w,e,t,z,sq_nonneg Z,show 0≤s*Z^3 by positivity]
  by_contra! bad
  have a := mul_le_mul_of_nonneg_right bad (show 0≤s*(4+1020*Z) by positivity)
  linarith only [a,p,y,w,e,large,mul_le_mul_of_nonneg_right large z.le,z,t,
    sq_nonneg Z,show 0≤s*Z^3 by positivity]

theorem cap {Z s P K S : ℤ} (high : 1000000≤Z)
    (p : P*den Z s=pNum Z s) (k : S-988+2*s=Z*K)
    (e : s*(S-1020)-(2+s*Z)*P= -72*Z^2-744*Z-1752) : s<100*Z := by
  by_contra! large
  obtain rfl := vanish high large p
  have t : 0<s := by omega
  obtain ⟨a,b⟩ := bounds high large (by simpa using p.symm)
  have low : 10≤S := by
    by_contra! bad
    linarith only [e,a,mul_le_mul_of_nonneg_right high (show 0≤Z by omega),high,
      mul_lt_mul_of_pos_left bad t]
  have up : S≤200 := by
    by_contra! bad
    linarith only [e,b,high,mul_lt_mul_of_pos_left bad t,sq_nonneg Z]
  have d : Z ∣ (988-S)*(1020-S)-3504 := by
    refine ⟨144*Z+1488-K*(1020-S),?_⟩
    linarith only [e,congrArg (fun r : ℤ => r*(1020-S)) k]
  have pos : 0<(988-S)*(1020-S)-3504 := by nlinarith only [low,up,sq_nonneg S]
  have ge := Int.le_of_dvd pos d
  nlinarith only [ge,high,low,up]

#print axioms cap
end ErdosWoods.Three.Benelux.Dividing.Ends.Ninth
