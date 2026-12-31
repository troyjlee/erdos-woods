import Three.BeneluxConcentrationPolynomial

/-!
# Signed residues of the squared cofactor

Write X = PL. A relation bL² = a modulo M gives bX² = P²a modulo
P²M. The exact ratio (s−2)/s lies strictly between zero and one.
Hence 0 < b ≤ P² excludes equality for every integer a, including zero.

If −A < a ≤ A, the strict bound M < sA follows whenever P²M divides V.
In particular this tests negative residues and arbitrary positive residues,
without requiring either of them to be squares.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Concentration
variable {X P L M V s b A D p e k d : ℕ} {a : ℤ}

private theorem short_interval {u v t : ℤ} (u0 : 0<u) (v0 : 0<v) (vu : v<u)
    (left : -t<a) (right : a≤t) :
    u*a-v ≠ 0 ∧ -(u*t)<u*a-v ∧ u*a-v<u*t := by
  have h := mul_le_mul_of_nonneg_left right u0.le
  have g := mul_le_mul_of_nonneg_left (show 1-t≤a by omega) u0.le
  refine ⟨?_,by linarith only [g,vu],by omega⟩
  rcases le_or_gt a 0 with l|r
  · have := mul_nonpos_of_nonneg_of_nonpos u0.le l
    omega
  have := mul_le_mul_of_nonneg_left (show 1≤a by omega) u0.le
  omega

/-- In the full range 1 ≤ b ≤ P² there is no exact exceptional ratio. -/
theorem cofactor_bound (low : 2<s) (gap : 2*V+(s-2)=s*X^2) (center : X=P*L)
    (dv : P^2*M∣V) (bp : 0<b) (bs : b≤P^2)
    (left : -(A:ℤ)<a) (right : a≤A) (rel : (b:ℤ)*L^2 ≡ a [ZMOD M]) : M < s*A := by
  have v0 : 0<(s-2)*b := Nat.mul_pos (by omega) bp
  have vu : (s-2)*b < s*P^2 :=
    (Nat.mul_lt_mul_of_pos_right (show s-2<s by omega) bp).trans_le (Nat.mul_le_mul_left _ bs)
  have v : 0 < ((s:ℤ)-2)*b := by
    rw [←Nat.cast_ofNat (n:=2),←Nat.cast_sub low.le,←Nat.cast_mul]
    exact_mod_cast v0
  have h : ((s:ℤ)-2)*b < (s:ℤ)*P^2 := by
    rw [←Nat.cast_ofNat (n:=2),←Nat.cast_sub low.le,←Nat.cast_mul]
    exact_mod_cast vu
  have r : (b:ℤ)*X^2 ≡ (P:ℤ)^2*a [ZMOD ↑(P^2*M)] := by
    rw [Nat.cast_mul,Nat.cast_pow,center,Nat.cast_mul,mul_pow,
      ←mul_assoc,mul_comm (b:ℤ),mul_assoc]
    exact rel.mul_left'
  have q := signed_dvd low.le gap dv r
  rw [show (s:ℤ)*((P:ℤ)^2*a-b)+2*b=(s:ℤ)*P^2*a-(s-2)*b by ring] at q
  obtain ⟨ne,l,r'⟩ := short_interval (v.trans h) v h left right
  have le : P^2*M ≤ ((s:ℤ)*P^2*a-(s-2)*b).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr ne) (Int.natAbs_dvd_natAbs.mpr q)
  apply Nat.lt_of_mul_lt_mul_left (a:=P^2)
  apply le.trans_lt
  rw [show P^2*(s*A)=s*P^2*A by ring]
  have cast : ((↑(s*P^2*A)):ℤ)=(s:ℤ)*P^2*A := by simp
  omega

/-- For a modulus not known to divide V, the test applies to the gcd. -/
theorem cofactor_gcd (low : 2<s) (gap : 2*V+(s-2)=s*X^2) (center : X=P*L)
    (dv : P^9*D∣V) (bp : 0<b) (bs : b≤P^2)
    (left : -(A:ℤ)<a) (right : a≤A) (rel : (b:ℤ)*L^2 ≡ a [ZMOD M]) :
    (P^7*D).gcd M < s*A := by
  have dvd : P^2*((P^7*D).gcd M) ∣ V := by
    have t := Nat.mul_dvd_mul (dvd_refl (P^2)) (Nat.gcd_dvd_left (P^7*D) M)
    rw [←mul_assoc,←pow_add] at t
    exact t.trans dv
  exact cofactor_bound low gap center dvd bp bs left right
    (rel.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)))

/-- The short relation forces a bound on the entire concentrated power
as soon as the modulus reaches sA. -/
theorem cofactor_power (low : 2<s) (gap : 2*V+(s-2)=s*X^2) (center : X=p^e*L)
    (dv : p^(9*e+d)∣V) (bp : 0<b) (bs : b≤(p^e)^2)
    (left : -(A:ℤ)<a) (right : a≤A) (rel : (b:ℤ)*L^2 ≡ a [ZMOD ↑(p^k)])
    (width : s*A ≤ p^k) : (p^e)^7*p^d < s*A := by
  have big : (p^e)^9*p^d∣V := by rw [←pow_mul,mul_comm e,←pow_add];exact dv
  have g := cofactor_gcd low gap center big bp bs left right rel
  rw [←pow_mul,←pow_add] at g ⊢
  rcases le_total (e*7+d) k with h|h
  · rwa [Nat.gcd_eq_left (Nat.pow_dvd_pow _ h)] at g
  rw [Nat.gcd_eq_right (Nat.pow_dvd_pow _ h)] at g
  exact (g.not_ge width).elim

/-- Direct use with an upper bound on s³ and a lower bound on
the selected p-part of the excess. -/
theorem cofactor_scaled (low : 2<s) (gap : 2*V+(s-2)=s*X^2) (center : X=p^e*L)
    (dv : p^(9*e+d)∣V) (bp : 0<b) (bs : b≤(p^e)^2)
    (left : -(A:ℤ)<a) (right : a≤A) (rel : (b:ℤ)*L^2 ≡ a [ZMOD ↑(p^k)])
    (small : 2^7*A≤(p^e)^7) (high : X^2*A^3≤(p^k)^3)
    (sx : s^3<X^2) (sd : s<2^7*p^d) : False := by
  have width : s*A ≤ p^k := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
    rw [mul_pow]
    exact (Nat.mul_le_mul_right _ sx.le).trans high
  have h := cofactor_power low gap center dv bp bs left right rel width
  have t := Nat.mul_le_mul_right A sd.le
  rw [mul_right_comm] at t
  exact h.not_ge (t.trans (Nat.mul_le_mul_right _ small))

#print axioms cofactor_scaled
#print axioms cofactor_bound
#print axioms cofactor_gcd

end ErdosWoods.Three.Benelux.Concentration
