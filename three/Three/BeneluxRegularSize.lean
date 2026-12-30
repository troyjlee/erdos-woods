import Three.BeneluxRegularQuartic

/-! # Comparison of the endpoint divisor with the eighth-power multiplier -/

set_option autoImplicit false
set_option maxHeartbeats 950000
namespace ErdosWoods.Three.Benelux.Regular

private theorem arithmetic {t : ℕ} (ht : 4 ≤ t) :
    (4*t^2-25)^3 ≤ t^7*(t+1) := by
  by_cases h : t<8
  · interval_cases t <;> decide
  have c : 64≤t^2 := by nlinarith
  have a := Nat.pow_le_pow_left (Nat.sub_le (4*t^2) 25) 3
  linarith only [a,Nat.mul_le_mul_right (t^6) c,Nat.zero_le (t^7)]

private theorem large {R S t : ℕ} (hr : 1<R) (hs : 1<S) (ht : 4≤t)
    (cop : R.Coprime S)
    (eq : (R^2)^2+t=(S^2)^2+t*(R^2)*(S^2) ∨ (S^2)^2+t=(R^2)^2+t*(S^2)*(R^2)) :
    (4*t^2-25)^15<R^16 := by
  have tp : 0<t := by omega
  have k : t^4*(t+1)<R^2 := by
    rcases eq with h|h
    · have l := (eleventh hs tp cop h).2.1
      have v : t+1≤t^2 := by nlinarith
      linarith only [l,Nat.mul_le_mul_left (t^4) v]
    exact (eleventh hr tp cop.symm h).1
  have a := Nat.pow_le_pow_left (arithmetic ht) 5
  have b := Nat.mul_le_mul_left (t^32*(t+1)^5)
    (Nat.pow_le_pow_left (Nat.le_succ t) 3)
  linarith only [a,b,Nat.pow_lt_pow_left k (by decide : 8≠0)]

private theorem small {R S : ℕ} {t : ℤ} (high : 1000≤R*S) (ht : t.natAbs<4)
    (eq : (R:ℤ)^4-S^4=t*((R:ℤ)^2*S^2-1)) :
    (4*t^2-25).natAbs^15<R^16 := by
  have g : 1000≤(R:ℤ)*S := by exact_mod_cast high
  have a : 1≤(R:ℤ)^2*S^2 := by nlinarith only [g,sq_nonneg ((R:ℤ)*S-1)]
  have q : (S:ℤ)^2 ≤ 4*R^2 := by
    by_contra! h
    have l : (-3:ℤ)≤t := by omega
    have cmp := mul_le_mul_of_nonneg_right l (sub_nonneg.mpr a)
    have z : (R:ℤ)^2 < (S:ℤ)^2 := by nlinarith only [h,sq_nonneg (R:ℤ)]
    nlinarith only [cmp,eq,mul_lt_mul_of_pos_right h (by nlinarith : 0<(S:ℤ)^2),
      mul_le_mul_of_nonneg_left z.le (sq_nonneg (R:ℤ))]
  have lb : 500≤R^2 := by
    have a : (S:ℤ)≤2*R := by nlinarith
    have b := mul_le_mul_of_nonneg_left a (by positivity : (0:ℤ)≤R)
    have : 500≤(R:ℤ)^2 := by nlinarith only [b,g]
    exact_mod_cast this
  have c : (4*t^2-25).natAbs≤25 := by
    have l : (-3:ℤ)≤t := by omega
    have u : t≤3 := by omega
    have : 4*t^2≤50 := by nlinarith
    have := sq_nonneg t
    omega
  linarith only [Nat.pow_le_pow_left c 15,Nat.pow_le_pow_left lb 8]

theorem size {R S : ℕ} {t : ℤ} (hr : 1<R) (hs : 1<S) (high : 1000≤R*S)
    (cop : R.Coprime S) (eq : (R:ℤ)^4-S^4=t*((R:ℤ)^2*S^2-1)) :
    4 ≤ (4*t^2-25).natAbs ∧ (4*t^2-25).natAbs^15<R^16 := by
  have e : (t.natAbs:ℤ)^2=t^2 := by simp
  by_cases h : t.natAbs<4
  · refine ⟨?_,small high h eq⟩
    have l : (-3:ℤ)≤t := by omega
    have u : t≤3 := by omega
    interval_cases t <;> decide
  have j : 64≤4*t^2 := by
    have z : (4:ℤ)≤t.natAbs := by omega
    nlinarith only [e,z]
  have a : (4*t^2-25).natAbs=4*t.natAbs^2-25 := by
    have z : (4:ℤ)*t.natAbs^2=4*t^2 := by rw [e]
    have y : ((4*t.natAbs^2 : ℕ):ℤ)=4*t^2 := by simp
    omega
  refine ⟨by omega,?_⟩
  rw [a]
  apply large hr hs (by omega) cop
  rcases le_total 0 t with p|p
  · left
    zify
    rw [abs_of_nonneg p]
    linarith only [eq]
  right
  zify
  rw [abs_of_nonpos p]
  linarith only [eq]

end ErdosWoods.Three.Benelux.Regular
