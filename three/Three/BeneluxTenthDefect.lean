import Three.BeneluxTenthRatio

/-!
# The factor missing from the complementary quotient

D = X/gcd(X,B) measures the failure of V to divide X⁸. It is
bounded above using the reduced ratio, and every prime of D has
multiplicity in X V greater than nine times its multiplicity in X.
-/
set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Tenth

theorem defect {X V B s : ℕ} (high : 1000≤X) (lo : 1024≤s)
    (v : 2*V=2+s*(X^2-1)) (prod : V*B=X^9) (fresh : ¬ V∣X^8) :
    let D := X / X.gcd B
    1<D ∧ D∣X ∧ D^9∣V ∧ V∣D*X^8 ∧ D^2∣s-2 ∧ D^8 < 2*s^3 ∧ X^2 ≤ 4*D*(s-2)^2 := by
  let D := X / X.gcd B
  let E := B / X.gcd B
  let g := X.gcd B
  have xp : 0<X := by omega
  have vp : 0<V := by omega
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ xp
  have x : D*g=X := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have b : E*g=B := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have co : D.Coprime E := Nat.coprime_div_gcd_div_gcd gp
  have dx : D∣X := Dvd.intro g x
  have id : V*E=D*X^8 := by
    apply Nat.eq_of_mul_eq_mul_right gp
    rw [mul_assoc,b,prod,mul_right_comm D,x,←pow_succ']
  have vd : V∣D*X^8 := ⟨E,id.symm⟩
  have dp : 1<D := by
    have po := Nat.pos_of_dvd_of_pos dx xp
    by_contra! h
    rw [show D=1 by omega,one_mul] at vd
    exact fresh vd
  have dv : D^9∣V := by
    apply (co.pow_left 9).dvd_of_dvd_mul_right
    rw [id,pow_succ' D 8]
    exact Nat.mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd dx 8)
  have form : 2*V+(s-2)=s*X^2 := by
    linarith only [v,Nat.sub_add_cancel (show 2≤s by omega),congrArg (fun u : ℕ => s*u)
      (Nat.sub_add_cancel (show 1≤X^2 by nlinarith))]
  have dt : D^2∣s-2 := by
    have a := (pow_dvd_pow D (show 2≤9 by decide)).trans dv
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right a 2)).mpr
    rw [form]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd dx 2) _
  refine ⟨dp,dx,dv,vd,dt,?_⟩
  obtain ⟨r,d,_,p,c,h,_,_,_,l⟩ := ratio high lo v (prod ▸ dvd_mul_right _ _)
  have mr : s-2 ≡ s*X^2 [MOD V] := by
    rw [←form];simp [Nat.ModEq]
  have u : V∣D*(s-2)^4 := by
    apply (((mr.pow 4).mul_left D).dvd_iff (dvd_refl V)).mpr
    rw [mul_pow,←pow_mul,mul_left_comm]
    exact dvd_mul_of_dvd_right vd _
  have sm : d≤D := by
    apply Nat.le_of_dvd (show 0<D by omega)
    apply c.symm.dvd_of_dvd_mul_right (n:=r)
    obtain ⟨a,ha⟩ := u
    refine ⟨a,?_⟩
    apply Nat.eq_of_mul_eq_mul_right vp
    rw [mul_assoc,h,mul_left_comm D,ha]
    ring
  have bound : s*D^9 < 2*(D*s^4) := by
    calc
      _ < 2*r*V := Nat.mul_lt_mul_of_lt_of_le (by omega) (Nat.le_of_dvd vp dv) (by omega)
      _ = 2*(d*(s-2)^4) := by rw [mul_assoc,h]
      _ ≤ _ := by gcongr;omega
  constructor
  · change D^8 < 2*s^3
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (s*D))
    linarith only [bound]
  change X^2 ≤ 4*D*(s-2)^2
  have k : 2*V < 4*D*(s-2)^3 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (s-2))
    have f := Nat.mul_lt_mul_of_pos_right (show s-2 < 2*r by omega) vp
    linarith only [f,h,Nat.mul_le_mul_right ((s-2)^4) sm]
  have u : X^2-1 < 4*D*(s-2)^2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (s-2))
    linarith only [v,k,Nat.mul_le_mul_right (X^2-1) (Nat.sub_le s 2)]
  omega

#print axioms defect
end ErdosWoods.Three.Benelux.Dividing.Tenth
