import Three.BeneluxTightLoss
import Three.BeneluxJoint

/-!
# Exact residuals for a common reverse cap of 42

Writing X = g r and Y = g s with g the gcd gives A = gcd(g,r) and
A ∣ r ∣ A^41. There is no separate upper bound on either residual in
the parameterization. The comparison raises all three gcds to the
common power 83·125·293, retaining both the square and cube residuals.
-/

set_option autoImplicit false
set_option exponentiation.threshold 3039875
set_option maxHeartbeats 1500000
namespace ErdosWoods.Three.Benelux.Next

structure Form (X Y e A r D I : ℕ) : Prop where
  wide : 2 ≤ A
  pr : 0 < r
  pd : 0 < D
  pi : 0 < I
  ar : A ∣ r
  div : D ∣ A^40
  split : A^41 = r*D
  hit : A*r ∣ X
  ay : A ∣ Y
  quotient : X^e = Y*(A^(e-1)*r^e*I)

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
    (cap : Y ∣ X^e) (back : X ∣ Y^42) (miss : ¬ X ∣ Y) : ∃ A r D I, Form X Y e A r D I ∧
      (X.gcd Y)^(e*42-1) = X^(e-1)*Y^41*(D^(e-1)*I^41) := by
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
  have da : r ∣ A^41 := by
    unfold A
    rw [←Nat.pow_gcd_pow]
    apply Nat.dvd_gcd _ (dvd_pow_self _ (by decide))
    simpa only [Nat.gcd_comm Y X] using reduced hy hx (m:=41) back
  have large : 2 ≤ A := by
    by_contra! bad
    have eq : r=1 := Nat.eq_one_of_dvd_one (by simpa [show A=1 by omega] using da)
    apply miss
    rw [←gr,eq,mul_one,←gs]
    exact dvd_mul_right _ _
  obtain ⟨D,hD⟩ := da
  have pd : 0 < D := Nat.pos_of_dvd_of_pos
    (show D ∣ A^41 by rw [hD];exact dvd_mul_left _ _) (Nat.pow_pos pa)
  have d40 : D ∣ A^40 := by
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
  have ident : X^(e-1)*Y^41*(D^(e-1)*I^41) = g^(e*42-1) := by
    calc
      _ = g^(e-1)*g^41*(r*D)^(e-1)*s^41*I^41 := by
        rw [←gr,←gs,mul_pow,mul_pow,mul_pow]; ring
      _ = g^(e-1)*g^41*(A^(e-1)*s*I)^41 := by
        rw [←hD,Nat.pow_right_comm A, mul_pow, mul_pow]; ring
      _ = _ := by rw [←hI,←pow_mul,←pow_add,←pow_add]; congr 1; omega
  refine ⟨A,r,D,I,⟨large,pr,pd,pi,ar,d40,hD,?_,ag.trans (Nat.gcd_dvd_right X Y),?_⟩,ident.symm⟩
  · rw [←gr]; exact Nat.mul_dvd_mul ag dvd_rfl
  · calc
      X^e = g*g^(e-1)*r^e := by rw [←gr,mul_pow,←pow_succ',Nat.sub_add_cancel he]
      _ = _ := by rw [hI,←gs];ac_rfl

private theorem factor {x y i e w R : ℕ}
    (scale : (e*42-1)*w = 3039875)
    (eq : ((x+i).gcd (y+i))^(e*42-1) = (x+i)^(e-1)*(y+i)^41*R) :
    x^((e-1)*w)*y^(41*w)*R^w ≤ ((x+i).gcd (y+i))^3039875 := by
  rw [pow_mul,pow_mul,←mul_pow,←mul_pow,←scale,pow_mul _ (e*42-1),eq]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _))) _

private theorem both {x y i j k R S : ℕ} (hx : 0 < x)
    (small : (x+i).gcd (y+i)*(x+j).gcd (y+j)*(x+k).gcd (y+k) < 2*y)
    (a : ((x+i).gcd (y+i))^(2*42-1) = (x+i)^(2-1)*(y+i)^41*R)
    (b : ((x+j).gcd (y+j))^(3*42-1) = (x+j)^(3-1)*(y+j)^41*S)
    (c : (x+k)^6*(y+k)^41 ∣ ((x+k).gcd (y+k))^(7*42-1)) :
    x^147513*y^2924079*(R^36625*S^24319) < 2^3039875*y^3039875 := by
  obtain ⟨T,eq⟩ := c
  have pt : 0 < T := Nat.pos_of_dvd_of_pos
    (show T ∣ ((x+k).gcd (y+k))^(7*42-1) by rw [eq]; exact dvd_mul_left _ _)
    (Nat.pow_pos (Nat.gcd_pos_of_pos_left _ (by omega)))
  have u := factor (e:=2) (w:=36625) (by decide) a
  have v := factor (e:=3) (w:=24319) (by decide) b
  have z := factor (e:=7) (w:=10375) (by decide) eq
  have z' := (Nat.le_mul_of_pos_right _ (Nat.pow_pos pt)).trans z
  have uv := Nat.mul_le_mul u v
  rw [mul_mul_mul_comm,mul_mul_mul_comm (x^_) (y^_),←pow_add,←pow_add] at uv
  have h := Nat.mul_le_mul uv z'
  rw [←mul_pow,←mul_pow] at h
  rw [mul_right_comm _ (R^36625*S^24319),mul_mul_mul_comm (x^_) (y^_),←pow_add,←pow_add] at h
  rw [←mul_pow]
  exact h.trans_lt (Nat.pow_lt_pow_left small (by decide))

/-- Both residuals can be kept simultaneously after division by the common height. -/
theorem joint_trade {x y i j k R S : ℕ} (hx : 0 < x) (lt : x < y)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (seven : y+k ∣ (x+k)^7) (reverse : x+k ∣ (y+k)^42)
    (hR : ((x+i).gcd (y+i))^83 = (x+i)^1*(y+i)^41*R)
    (hS : ((x+j).gcd (y+j))^125 = (x+j)^2*(y+j)^41*S) :
    x^147513*(R^36625*S^24319) < 2^3039875*y^115796 := by
  apply (Nat.mul_lt_mul_right (Nat.pow_pos (hx.trans lt) (n:=2924079))).mp
  rw [mul_assoc (2^3039875),←pow_add,mul_right_comm]
  exact both hx (Tight.product hx lt hi hj hk ij jk ik) hR hS
    (joint_power (by decide) (by decide) seven reverse)

-- Keep the two forward caps explicit in the common application interface.
-- Their numerical force is already incorporated in the residual equalities.
set_option linter.unusedVariables false in
/-- Individual square and cube residual estimates at reverse cap 42. -/
theorem trade {x y i j k R S : ℕ} (hx : 0 < x) (lt : x < y)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^42 ∧ x+j ∣ (y+j)^42 ∧ x+k ∣ (y+k)^42)
    (hR : ((x+i).gcd (y+i))^83 = (x+i)^1*(y+i)^41*R)
    (hS : ((x+j).gcd (y+j))^125 = (x+j)^2*(y+j)^41*S) :
    x^147513*R^36625 < 2^3039875*y^115796 ∧
    x^147513*S^24319 < 2^3039875*y^115796 := by
  have t := joint_trade hx lt hi hj hk ij jk ik seven back.2.2 hR hS
  have pr : 0 < R := Nat.pos_of_dvd_of_pos
    (show R ∣ ((x+i).gcd (y+i))^83 by rw [hR]; exact dvd_mul_left _ _)
    (Nat.pow_pos (Nat.gcd_pos_of_pos_left _ (by omega)))
  have ps : 0 < S := Nat.pos_of_dvd_of_pos
    (show S ∣ ((x+j).gcd (y+j))^125 by rw [hS]; exact dvd_mul_left _ _)
    (Nat.pow_pos (Nat.gcd_pos_of_pos_left _ (by omega)))
  exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos ps))) t,
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos pr))) t⟩

#print axioms form_exact
#print axioms trade
end ErdosWoods.Three.Benelux.Next
