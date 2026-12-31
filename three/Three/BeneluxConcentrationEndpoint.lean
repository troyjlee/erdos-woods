import Three.BeneluxConcentrationPolynomial

/-!
# Rational approximations to either endpoint quotient

Let T be the integer quotient at the left or right endpoint and V the
center quotient. Modulo a divisor of V one has T(1±X) = 1. If bT = a
modulo the same divisor, it also divides 2a²+s b(b−2a). This norm is
nonzero and its s-term is only linear in a for fixed denominator b.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Concentration
open private norm_ne from Three.BeneluxConcentrationPolynomial

variable {M V X s T : ℕ} {a b : ℤ}

theorem linear_bound (low : 2<s) (gap : 2*V+(s-2)=s*X^2) (dv : M∣V)
    (rel : (b*X)^2 ≡ a^2 [ZMOD M]) (ne : a≠0 ∨ b≠0) :
    M ≤ ((s:ℤ)*(a^2-b^2)+2*b^2).natAbs := by
  rw [mul_pow] at rel
  apply signed_bound low.le gap dv rel
  intro h
  by_cases nz : b=0
  · rw [nz,zero_pow (by decide : 2≠0),mul_zero] at h
    exact (mul_ne_zero (show (s:ℤ)≠0 by omega) (pow_ne_zero _ (ne.resolve_right (by simp [nz])))) h
  exact norm_ne (t:=(s:ℤ)*a) low nz (by rw [mul_pow,pow_two (s:ℤ),mul_assoc,
    h,mul_assoc,sub_self])

/-- The second alternative is XV−1=(X−1)T, written without subtraction. -/
theorem endpoint_bound (low : 2<s) (gap : 2*V+(s-2)=s*X^2) (dv : M∣V)
    (side : X*V+1=(X+1)*T ∨ X*V+T=X*T+1)
    (bp : b≠0) (rel : b*T ≡ a [ZMOD M]) :
    M ≤ ((s:ℤ)*b*(b-2*a)+2*a^2).natAbs := by
  have z := Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr dv)
  have r : (a*X)^2 ≡ (b-a)^2 [ZMOD M] := by
    rcases side with right|left
    · have h : (X:ℤ)*V+1=(X+1)*T := by exact_mod_cast right
      have m := ((z.mul_left (X:ℤ)).add_right 1).mul_left b
      rw [h,mul_zero,zero_add,mul_one,mul_left_comm] at m
      have t := ((rel.symm.mul_left (X+1)).trans m).sub_right a
      rw [show ((X:ℤ)+1)*a-a=a*X by ring] at t
      exact t.pow 2
    have h : (X:ℤ)*V+T=X*T+1 := by exact_mod_cast left
    have m := ((z.mul_left (X:ℤ)).sub_left 1).mul_left b
    rw [show 1-(X:ℤ)*V=(1-X)*T by linarith only [h],mul_zero,sub_zero,mul_one,
      mul_left_comm] at m
    have t := ((rel.symm.mul_left (1-X)).trans m).sub_right a
    rw [show (1-(X:ℤ))*a-a=-(a*X) by ring] at t
    simpa only [neg_sq] using t.pow 2
  have nz : b-a≠0 ∨ a≠0 := by omega
  rw [show (s:ℤ)*b*(b-2*a)+2*a^2=(s:ℤ)*((b-a)^2-a^2)+2*a^2 by ring]
  exact linear_bound low gap dv r nz

theorem endpoint_residue (low : 2<s) (gap : 2*V+(s-2)=s*X^2) (dv : M∣V)
    (side : X*V+1=(X+1)*T ∨ X*V+T=X*T+1) (rel : (T:ℤ) ≡ a [ZMOD M]) :
    M ≤ s*(1+2*a.natAbs)+2*a.natAbs^2 := by
  have h := endpoint_bound low gap dv side (show (1:ℤ)≠0 by decide) (by rwa [one_mul] : 1*T ≡ a [ZMOD M])
  rw [mul_one] at h
  apply (h.trans (Int.natAbs_add_le _ _)).trans
  simp only [Int.natAbs_mul,Int.natAbs_pow]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  have q := Int.natAbs_sub_le 1 (2*a)
  rw [Int.natAbs_mul] at q
  exact q

/-- When M contains P⁹ times more than s/128 and P² ≤ s, each signed
representative of either endpoint quotient has magnitude above
the square root of P¹¹/512. -/
theorem endpoint_scaled {P : ℕ} (low : 2<s) (gap : 2*V+(s-2)=s*X^2) (dv : M∣V)
    (side : X*V+1=(X+1)*T ∨ X*V+T=X*T+1) (rel : (T:ℤ) ≡ a [ZMOD M])
    (base : 3≤P) (ps : P^2≤s) (large : s*P^9<2^7*M) :
    P^11 < 2^9*a.natAbs^2 := by
  have h := endpoint_residue low gap dv side rel
  by_cases sq : M≤4*a.natAbs^2
  · calc
      P^11 = P^2*P^9 := pow_add P 2 9
      _ ≤ s*P^9 := Nat.mul_le_mul_right _ ps
      _ < 2^7*M := large
      _ ≤ 2^9*a.natAbs^2 := by omega
  have u : P^9 < 256*(1+2*a.natAbs) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=s)
    rw [show s*(256*(1+2*a.natAbs))=256*(s*(1+2*a.natAbs)) by ring]
    omega
  have big := Nat.pow_le_pow_left base 9
  have g := Nat.pow_lt_pow_left (show P^9 < 768*a.natAbs by omega) (by decide : 2≠0)
  have f := Nat.mul_le_mul_left (P^11) (show 1152≤P^7 from
    le_trans (by decide : 1152≤(3:ℕ)^7) (Nat.pow_le_pow_left base _))
  rw [←pow_mul,mul_pow] at g
  rw [←pow_add, show 11+7=(9:ℕ)*2 by decide] at f
  omega

#print axioms endpoint_scaled
#print axioms linear_bound
#print axioms endpoint_residue
end ErdosWoods.Three.Benelux.Concentration
