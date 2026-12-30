import Three.BeneluxEvenSextic

/-! # Comparison of the endpoint divisor with the eighth-power multiplier -/

set_option autoImplicit false
set_option maxHeartbeats 950000
namespace ErdosWoods.Three.Benelux.Regular

private theorem small_box :
    ∀ i : Fin 46, ∀ j : Fin 92, 1000 ≤ i.val*j.val → i.val ≠ j.val →
    ¬ (((i.val:ℤ)^2*j.val^2-1) ∣ (i.val:ℤ)^4-j.val^4) := by
  decide +kernel

private theorem large {R S t : ℕ} (hr : 1<R) (hs : 1<S) (ht : 4≤t)
    (cop : R.Coprime S)
    (eq : (R^2)^2+t=(S^2)^2+t*(R^2)*(S^2) ∨ (S^2)^2+t=(R^2)^2+t*(S^2)*(R^2)) :
    (4*t^2-25)^19<R^16 := by
  have k : t^7<R^2 := by
    rcases eq with h|h
    · exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega : 0<t) (by decide : 7≤8))
        (fifteenth hs ht cop h).2
    exact (fifteenth hr ht cop.symm h).1
  apply lt_of_le_of_lt _ (show t^56<R^16 by
    rw [show 56=7*8 by rfl,show 16=2*8 by rfl,pow_mul,pow_mul]
    exact Nat.pow_lt_pow_left k (by decide))
  by_cases h : t=4
  · subst t; decide
  have l := Nat.pow_le_pow_left (by omega : 5≤t) 18
  have c : 4^19≤t^18 := le_trans (by decide : (4:ℕ)^19≤5^18) l
  calc
    _ ≤ (4*t^2)^19 := Nat.pow_le_pow_left (Nat.sub_le _ _) 19
    _ ≤ _ := by rw [mul_pow,←pow_mul,show 56=18+2*19 by rfl,pow_add]
                exact Nat.mul_le_mul_right _ c

private theorem small {R S : ℕ} {t : ℤ} (hr : 1<R) (cop : R.Coprime S)
    (high : 1000≤R*S) (ht : t.natAbs<4)
    (eq : (R:ℤ)^4-S^4=t*((R:ℤ)^2*S^2-1)) :
    (4*t^2-25).natAbs^19<R^16 := by
  have g : 1000≤(R:ℤ)*S := by exact_mod_cast high
  have a : 1≤(R:ℤ)^2*S^2 := by nlinarith only [g,sq_nonneg ((R:ℤ)*S-1)]
  have q : (S:ℤ)^2 ≤ 4*R^2 := by
    by_contra! h
    have l : (-3:ℤ)≤t := by omega
    have cmp := mul_le_mul_of_nonneg_right l (sub_nonneg.mpr a)
    have z : (R:ℤ)^2 < (S:ℤ)^2 := by nlinarith only [h,sq_nonneg (R:ℤ)]
    nlinarith only [cmp,eq,mul_lt_mul_of_pos_right h (by nlinarith : 0<(S:ℤ)^2),
      mul_le_mul_of_nonneg_left z.le (sq_nonneg (R:ℤ))]
  have lb : 46≤R := by
    by_contra! h
    have b : (S:ℤ)≤2*R := by nlinarith
    have ne : R≠S := by
      rintro rfl
      have hp := cop.gcd_eq_one
      rw [Nat.gcd_self] at hp
      rw [hp] at hr
      omega
    exact small_box ⟨R,h⟩ ⟨S,by omega⟩ high ne ⟨t,eq.trans (mul_comm _ _)⟩
  have c : (4*t^2-25).natAbs≤25 := by
    have l : (-3:ℤ)≤t := by omega
    have u : t≤3 := by omega
    have : 4*t^2≤50 := by nlinarith
    have := sq_nonneg t
    omega
  linarith only [Nat.pow_le_pow_left c 19,Nat.pow_le_pow_left lb 16]

theorem size19 {R S : ℕ} {t : ℤ} (hr : 1<R) (hs : 1<S) (high : 1000≤R*S)
    (cop : R.Coprime S) (eq : (R:ℤ)^4-S^4=t*((R:ℤ)^2*S^2-1)) :
    4 ≤ (4*t^2-25).natAbs ∧ (4*t^2-25).natAbs^19<R^16 := by
  have e : (t.natAbs:ℤ)^2=t^2 := by simp
  by_cases h : t.natAbs<4
  · refine ⟨?_,small hr cop high h eq⟩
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
