import Three.BeneluxCenterMissing

/-! # Orienting the Vieta descent by the smaller factor of X⁸ -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta

private theorem directions {z : ℤ} (hz : 0<z) (n : ℕ) :
    0≤orbit z (2*n) ∧ orbit z (2*n) ≤ -orbit z (2*n+1) := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    rw [Nat.mul_succ,orbit.eq_3 z (2*n+1),orbit.eq_3 z (2*n)]
    let a := orbit z (2*n)
    let b := orbit z (2*n+1)
    change 0≤a ∧ a ≤ -b at ih
    let c := other z a b
    have neg : b≤0 := by omega
    have high : z-b≤c := by
      unfold c other
      linarith only [ih.2,mul_nonpos_of_nonneg_of_nonpos hz.le neg]
    change 0≤c ∧ c≤ -other z b c
    refine ⟨by omega,?_⟩
    unfold other
    linarith only [high,mul_le_mul_of_nonneg_right (show 1≤z by omega)
      (show 0≤c by omega),hz,neg]

theorem ordered_shape {z u v : ℤ} (hz : 0<z) (hv : v<0) (big : -v<u)
    (law : Law z u v) :
    Regular u v ∨ ∃ n : ℕ, 0<n ∧
      u=z*U z (n+1)*(U z (n+1)-U z n) ∧ N u v=z*(U z (n+1)-U z n)^4 := by
  have pos : 0<u := by omega
  rcases descend law (.inl hz) with r|⟨n,hu,he⟩|⟨n,he,hu⟩
  · exact .inl r
  · exfalso
    rcases Nat.even_or_odd n with ⟨m,hm⟩|⟨m,hm⟩
    · rw [←two_mul] at hm;subst n
      have := directions hz m
      omega
    · subst n
      have := directions hz m
      omega
  · rcases Nat.even_or_odd n with ⟨m,hm⟩|⟨m,hm⟩
    · rw [←two_mul] at hm;subst n
      have := directions hz m
      omega
    · subst n
      have mp : 0<m := by
        by_contra! h
        rw [show m=0 by omega] at he
        exact hv.ne (by rw [he];rfl)
      exact .inr ⟨m,mp,hu.trans (orbit_odd z m).2,by rw [N_comm,he,hu,norm_odd]⟩

theorem regular_split {X V W : ℕ} {v : ℤ} (xp : 0<X)
    (prod : V*W=X^8) (reg : Regular (X^2 : ℤ) v) (hv : N (X^2 : ℤ) v=V) :
    ∃ R S : ℕ, X=R*S ∧ R.Coprime S ∧ V=R^8 ∧ W=S^8 := by
  obtain ⟨a,b,_,e,_,nv,ap,_⟩ := reg
  have x : X^2=a.natAbs*b.natAbs := by
    simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using congrArg Int.natAbs e
  have val : V=a.natAbs^4 := by
    simpa only [Int.natAbs_pow,Int.natAbs_natCast] using congrArg Int.natAbs (hv.symm.trans nv)
  have co : a.natAbs.Coprime b.natAbs := by
    apply Nat.coprime_of_dvd
    intro p hp da db
    exact ap p hp (Int.natCast_dvd.mpr db) (Int.natCast_dvd.mpr da)
  obtain ⟨R,r⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr co.gcd_eq_one) x.symm
  obtain ⟨S,s⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr co.symm.gcd_eq_one)
    (by rw [mul_comm];exact x.symm : b.natAbs*a.natAbs=X^2)
  rw [r,s,←mul_pow] at x
  have xs := (Nat.pow_left_inj (by decide : 2≠0)).mp x
  have vr : V=R^8 := by rw [val,r,←pow_mul]
  rw [r,s,Nat.coprime_pow_left_iff (by decide),Nat.coprime_pow_right_iff (by decide)] at co
  refine ⟨R,S,xs,co,vr,?_⟩
  have vp : 0<V := Nat.pos_of_mul_pos_right (prod ▸ (by positivity : 0<X^8))
  apply Nat.eq_of_mul_eq_mul_left vp
  rw [prod,xs,mul_pow,vr]

#print axioms ordered_shape
#print axioms regular_split
end ErdosWoods.Three.Benelux.Vieta
