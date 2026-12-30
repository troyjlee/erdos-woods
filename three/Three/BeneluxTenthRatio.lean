import Three.BeneluxEightZero

/-!
# The reduced fourth ratio in the tenth-power case

Write t=s−2 and r/d=t⁴/V in lowest terms. Since V divides X⁹
and is congruent to −t/2 modulo X² up to a factor of two, V²
divides t⁹. Consequently d² divides t and d⁹ divides V.
Reduction modulo s forces 2r and 32d to be congruent. The equality
case is the same nonsquare as in the eighth-power argument.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Tenth

private theorem reduce {t V : ℕ} (tp : 0<t) (vp : 0<V) (dvd : V^2 ∣ t^9) :
    ∃ r d : ℕ, 0<r ∧ 0<d ∧ r.Coprime d ∧ r*V=d*t^4 ∧ d^2∣t ∧ d^9∣V := by
  obtain ⟨r,d,co,h,k⟩ := Nat.exists_coprime (t^4) V
  have e : r*V=d*t^4 := by
    calc
      _ = r*(d*((t^4).gcd V)) := by rw [←k]
      _ = d*t^4 := by rw [mul_left_comm,←h]
  have dp : 0<d := Nat.pos_of_mul_pos_right (k ▸ vp : 0<d*((t^4).gcd V))
  have rp : 0<r := Nat.pos_of_mul_pos_right (e.symm ▸ (by positivity : 0<d*t^4))
  have dt : d^2∣t := by
    apply (co.symm.pow 2 2).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_right (by positivity : 0<t^8)
    rw [show d^2*t^8=(d*t^4)^2 by ring,←e,mul_pow,
      mul_assoc (r^2),←pow_succ' t 8]
    exact Nat.mul_dvd_mul (dvd_refl _) dvd
  have dv : d^9∣V := by
    apply (co.symm.pow_left 9).dvd_of_dvd_mul_left
    rw [e,show d^9=d*(d^2)^4 by ring]
    exact Nat.mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd dt _)
  exact ⟨r,d,rp,dp,co,e,dt,dv⟩

theorem ratio {X V s : ℕ} (high : 1000≤X) (lo : 1024≤s)
    (v : 2*V=2+s*(X^2-1)) (dvd : V∣X^9) :
    ∃ r d : ℕ, 0<r ∧ 0<d ∧ r.Coprime d ∧ r*V=d*(s-2)^4 ∧
      d^2∣s-2 ∧ d^9∣V ∧ 2*r ≡ 32*d [MOD s] ∧ s+32*d≤2*r := by
  have vp : 0<V := by omega
  let t := s-2
  have te : t+2=s := by unfold t;omega
  have tp : 0<t := by omega
  have form : 2*V+t=s*X^2 := by
    linarith only [v,te,congrArg (fun u : ℕ => s*u) (Nat.sub_add_cancel
      (show 1≤X^2 by nlinarith))]
  have dt : V.gcd (X^2) ∣ t := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left V (X^2)) 2)).mpr
    rw [form]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have d2 : V^2 ∣ t^9 := by
    have f : V^2 ∣ (X^2)^9 := by rw [←pow_mul,mul_comm 2, pow_mul];exact pow_dvd_pow_of_dvd dvd 2
    exact (Nat.dvd_gcd (pow_dvd_pow V (by decide : 2≤9)) f).trans
      (by rw [Nat.pow_gcd_pow];exact pow_dvd_pow_of_dvd dt 9)
  obtain ⟨r,d,rp,dp,co,h,ds,dv⟩ := reduce tp vp d2
  have cm : 2*r ≡ 32*d [MOD s] := by
    have a : 2*V ≡ 2 [MOD s] := by rw [v];simp [Nat.ModEq]
    have b : t^2 ≡ 4 [MOD s] := by
      rw [Nat.modEq_iff_dvd]
      refine ⟨2-(t:ℤ),?_⟩
      rw [←te];push_cast;ring
    calc
      _ ≡ 2*V*r [MOD s] := (a.mul_right _).symm
      _ = t^4*(2*d) := by linarith only [h]
      _ ≡ _ [MOD s] := by
        rw [show t^4=(t^2)^2 by ring,show 32*d=4^2*(2*d) by ring]
        exact (b.pow 2).mul_right _
  have ne : 2*r≠32*d := by
    intro bad
    have id : 16*V=t^4 := by
      apply Nat.eq_of_mul_eq_mul_left dp
      linarith only [h,congrArg (fun k : ℕ => k*V) bad]
    apply Eight.zero_case (X:=(X:ℤ)) (u:=(t:ℤ)) (by omega) (by omega)
    zify at id form te
    apply mul_right_cancel₀ (show (s:ℤ)≠0 by omega)
    linear_combination id - 8 * form + ((t:ℤ)^3-2*t^2+4*t)*te
  have sm : 32*d<s := by
    have z := Nat.le_of_dvd tp ds
    by_contra! bad
    nlinarith only [z,te,lo,Nat.pow_le_pow_left bad 2]
  have cmp : 32*d ≤ 2*r := by
    by_contra! low
    rw [Nat.ModEq,Nat.mod_eq_of_lt sm,Nat.mod_eq_of_lt (low.trans sm)] at cm
    exact ne cm
  have bound := Nat.le_of_dvd (show 0<2*r-32*d by omega)
    ((Nat.modEq_iff_dvd' cmp).mp cm.symm)
  exact ⟨r,d,rp,dp,co,h,ds,dv,cm,by omega⟩

end ErdosWoods.Three.Benelux.Dividing.Tenth
