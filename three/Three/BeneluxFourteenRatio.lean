import Three.BeneluxFourteenZero

/-!
# Reducing the sixth power of s−2 divided by V

Write (s−2)⁶/V = r/d in lowest terms. Since V divides X¹³, the
denominator satisfies d² ∣ s−2 and d¹³ ∣ V. Also 2r ≡ 128d mod s.
The equality 2r = 128d leads to the nonsquare from FourteenZero.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Fourteen

private theorem reduce {t V : ℕ} (tp : 0<t) (vp : 0<V) (dvd : V^2 ∣ t^13) :
    ∃ r d : ℕ, 0<r ∧ 0<d ∧ r.Coprime d ∧ r*V=d*t^6 ∧ d^2∣t ∧ d^13∣V := by
  obtain ⟨r,d,co,h,k⟩ := Nat.exists_coprime (t^6) V
  have e : r*V=d*t^6 := by
    calc
      _ = r*(d*((t^6).gcd V)) := by rw [←k]
      _ = d*t^6 := by rw [mul_left_comm,←h]
  have dp : 0<d := Nat.pos_of_mul_pos_right (k ▸ vp : 0<d*((t^6).gcd V))
  have rp : 0<r := Nat.pos_of_mul_pos_right (e.symm ▸ (by positivity : 0<d*t^6))
  have dt : d^2∣t := by
    apply (co.symm.pow 2 2).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_right (by positivity : 0<t^12)
    rw [show d^2*t^12=(d*t^6)^2 by ring,←e,mul_pow,
      mul_assoc (r^2),←pow_succ' t 12]
    exact Nat.mul_dvd_mul (dvd_refl _) dvd
  have dv : d^13∣V := by
    apply (co.symm.pow_left 13).dvd_of_dvd_mul_left
    rw [e,show d^13=d*(d^2)^6 by ring]
    exact Nat.mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd dt _)
  exact ⟨r,d,rp,dp,co,e,dt,dv⟩

theorem ratio {X V s : ℕ} (high : 1000≤X) (lo : 16384≤s)
    (v : 2*V=2+s*(X^2-1)) (dvd : V∣X^13) :
    ∃ r d : ℕ, 0<r ∧ 0<d ∧ r.Coprime d ∧ r*V=d*(s-2)^6 ∧
      d^2∣s-2 ∧ d^13∣V ∧ 2*r ≡ 128*d [MOD s] ∧ s+128*d≤2*r := by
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
  have d2 : V^2 ∣ t^13 := by
    have f : V^2 ∣ (X^2)^13 := by rw [←pow_mul,mul_comm 2, pow_mul];exact pow_dvd_pow_of_dvd dvd 2
    exact (Nat.dvd_gcd (pow_dvd_pow V (by decide : 2≤13)) f).trans
      (by rw [Nat.pow_gcd_pow];exact pow_dvd_pow_of_dvd dt 13)
  obtain ⟨r,d,rp,dp,co,h,ds,dv⟩ := reduce tp vp d2
  have cm : 2*r ≡ 128*d [MOD s] := by
    have a : 2*V ≡ 2 [MOD s] := by rw [v];simp [Nat.ModEq]
    have b : t^2 ≡ 4 [MOD s] := by
      rw [Nat.modEq_iff_dvd]
      refine ⟨2-(t:ℤ),?_⟩
      rw [←te];push_cast;ring
    calc
      _ ≡ 2*V*r [MOD s] := (a.mul_right _).symm
      _ = t^6*(2*d) := by linarith only [h]
      _ ≡ _ [MOD s] := by
        rw [show t^6=(t^2)^3 by ring,show 128*d=4^3*(2*d) by ring]
        exact (b.pow 3).mul_right _
  have ne : 2*r≠128*d := by
    intro bad
    have id : 64*V=t^6 := by
      apply Nat.eq_of_mul_eq_mul_left dp
      linarith only [h,congrArg (fun k : ℕ => k*V) bad]
    exact zero (by omega) te form id
  have sm : 128*d<s := by
    have z := Nat.le_of_dvd tp ds
    by_contra! bad
    nlinarith only [z,te,lo,Nat.pow_le_pow_left bad 2]
  have cmp : 128*d ≤ 2*r := by
    by_contra! low
    rw [Nat.ModEq,Nat.mod_eq_of_lt sm,Nat.mod_eq_of_lt (low.trans sm)] at cm
    exact ne cm
  have bound := Nat.le_of_dvd (show 0<2*r-128*d by omega)
    ((Nat.modEq_iff_dvd' cmp).mp cm.symm)
  exact ⟨r,d,rp,dp,co,h,ds,dv,cm,by omega⟩

end ErdosWoods.Three.Benelux.Dividing.Fourteen
