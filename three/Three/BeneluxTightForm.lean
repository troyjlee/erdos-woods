import Three.BeneluxTightGap

/-!
# A finite parameterization of the short forward quotient

Write X = g r and Y = g s with g their gcd. The decreasing factor
A = gcd(g,r) satisfies A ∣ r ∣ A^40. The forward quotient and the
residual of the joint divisibility are then products of small integers
and powers of r and A^40 / r.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ErdosWoods.Three.Benelux.Tight

structure Form (X Y e A r D I : ℕ) : Prop where
  wide : 2 ≤ A
  pr : 0 < r
  pd : 0 < D
  pi : 0 < I
  ar : A ∣ r
  div : D ∣ A^39
  split : A^40 = r*D
  hit : A*r ∣ X
  ay : A ∣ Y
  quotient : X^e = Y*(A^(e-1)*r^e*I)
  residual : D^(e-1)*I^40 < 2^(e*41-1)

private theorem reduced {X Y m : ℕ} (hx : 0 < X) (_hy : 0 < Y)
    (cap : Y ∣ X^(m+1)) :
    Y / X.gcd Y ∣ (X.gcd Y)^m := by
  let g := X.gcd Y
  have pl : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have hi : g*(Y/g) ∣ g*g^m := by
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right X Y),←pow_succ',←Nat.pow_gcd_pow]
    exact Nat.dvd_gcd cap (dvd_pow_self _ (by omega))
  exact Nat.dvd_of_mul_dvd_mul_left pl hi

theorem form_exact {X Y e : ℕ} (hx : 0 < X) (hy : 0 < Y) (he : 1 ≤ e)
    (cap : Y ∣ X^e) (back : X ∣ Y^41) (miss : ¬ X ∣ Y)
    (hR : Residual X Y e) : ∃ A r D I, Form X Y e A r D I ∧
      (X.gcd Y)^(e*41-1) = X^(e-1)*Y^40*(D^(e-1)*I^40) := by
  let g := X.gcd Y
  let r := X/g
  let s := Y/g
  let A := g.gcd r
  have pg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have gr : g*r=X := Nat.mul_div_cancel' (Nat.gcd_dvd_left X Y)
  have gs : g*s=Y := Nat.mul_div_cancel' (Nat.gcd_dvd_right X Y)
  have pr : 0 < r := Nat.pos_of_dvd_of_pos (by rw [←gr]; exact dvd_mul_left _ _) hx
  have ag : A ∣ g := Nat.gcd_dvd_left _ _
  have ar : A ∣ r := Nat.gcd_dvd_right _ _
  have pa : 0 < A := Nat.gcd_pos_of_pos_left _ pg
  have da : r ∣ A^40 := by
    unfold A
    rw [←Nat.pow_gcd_pow]
    apply Nat.dvd_gcd _ (dvd_pow_self _ (by decide))
    simpa only [Nat.gcd_comm Y X] using reduced hy hx (m:=40) back
  have large : 2 ≤ A := by
    by_contra! bad
    have eq : r=1 := Nat.eq_one_of_dvd_one (by simpa [show A=1 by omega] using da)
    apply miss
    rw [←gr,eq,mul_one,←gs]
    exact dvd_mul_right _ _
  obtain ⟨D,hD⟩ := da
  have pd : 0 < D := Nat.pos_of_dvd_of_pos
    (show D ∣ A^40 by rw [hD];exact dvd_mul_left _ _) (Nat.pow_pos pa)
  have d39 : D ∣ A^39 := by
    apply Nat.dvd_of_mul_dvd_mul_left pa
    rw [←pow_succ',hD]
    exact Nat.mul_dvd_mul ar dvd_rfl
  have sd : s ∣ g^(e-1) := reduced hx hy (by rwa [Nat.sub_add_cancel he])
  have both : A^(e-1)*s ∣ g^(e-1) := by
    have cop : r.Coprime s := Nat.coprime_div_gcd_div_gcd pg
    exact ((cop.of_dvd_left ar).pow_left _).mul_dvd_of_dvd_of_dvd
      (pow_dvd_pow_of_dvd ag _) sd
  obtain ⟨I,hI⟩ := both
  have pi : 0 < I := Nat.pos_of_dvd_of_pos
    (show I ∣ g^(e-1) by rw [hI];exact dvd_mul_left _ _) (Nat.pow_pos pg)
  have ident : X^(e-1)*Y^40*(D^(e-1)*I^40) = g^(e*41-1) := by
    calc
      _ = g^(e-1)*g^40*(r*D)^(e-1)*s^40*I^40 := by
        rw [←gr,←gs,mul_pow,mul_pow,mul_pow]; ring
      _ = g^(e-1)*g^40*(A^(e-1)*s*I)^40 := by
        rw [←hD,Nat.pow_right_comm A, mul_pow, mul_pow]; ring
      _ = _ := by rw [←hI,←pow_mul,←pow_add,←pow_add]; congr 1; omega
  refine ⟨A,r,D,I,⟨large,pr,pd,pi,ar,d39,hD,?_,ag.trans (Nat.gcd_dvd_right X Y),?_,?_⟩,ident.symm⟩
  · rw [←gr]; exact Nat.mul_dvd_mul ag dvd_rfl
  · calc
      X^e = g*g^(e-1)*r^e := by rw [←gr,mul_pow,←pow_succ',Nat.sub_add_cancel he]
      _ = _ := by rw [hI,←gs];ac_rfl
  · obtain ⟨R,bound,eq⟩ := hR
    have final : D^(e-1)*I^40 = R := Nat.mul_left_cancel
      (by positivity : 0 < X^(e-1)*Y^40) (ident.trans eq)
    exact final.trans_lt bound

theorem form {X Y e : ℕ} (hx : 0 < X) (hy : 0 < Y) (he : 1 ≤ e)
    (cap : Y ∣ X^e) (back : X ∣ Y^41) (miss : ¬ X ∣ Y)
    (hR : Residual X Y e) : ∃ A r D I, Form X Y e A r D I := by
  obtain ⟨A,r,D,I,f,_⟩ := form_exact hx hy he cap back miss hR
  exact ⟨A,r,D,I,f⟩

#print axioms form
end ErdosWoods.Three.Benelux.Tight
