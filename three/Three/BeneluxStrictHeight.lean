import Three.BeneluxTenthNormalized

/-!
# Height descent under the strict fourth-power threshold

For R = ha + D and a ≤ D, expansion gives (a+D)⁴ ≤ D⁴ + 15aD³.
When D ≥ 32 and N > D⁴ this forces a = 1 and R = (1+D)⁴.
The latter equality would give N ≡ 3D modulo D², impossible since D³ ∣ N.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator

variable {X V N h D R a : ℕ}

private theorem strict_width (d : 32≤D) (big : D^4<N) (dn : D^3∣N)
    (hn : N+1=h) (ap : 0<a) (eq : R=h*a+D) (rel : R∣(a+D)^4) : D≤a := by
  by_contra! small
  have narrow : (a+D)^4 ≤ D^4+15*a*D^3 := by
    have m1 := Nat.mul_le_mul_left (a*D^2) small.le
    have m2 := Nat.mul_le_mul_left (a^2*D) small.le
    have m3 := Nat.mul_le_mul_left (a^3) small.le
    nlinarith only [m1,m2,m3]
  have top : 2*(a+D)^4 ≤ 2*D^4+a*D^4 := by
    have m := Nat.mul_le_mul_left (a*D^3) (show 30≤D by omega)
    nlinarith only [narrow,m]
  have pos : 0<(a+D)^4 := by positivity
  have le := Nat.le_of_dvd pos rel
  have low : a*D^4 < R := by
    rw [mul_comm a]
    exact (Nat.mul_lt_mul_of_pos_right (show D^4<h by omega) ap).trans_le (by omega)
  have one : a=1 := by
    by_contra ne
    have t := Nat.mul_le_mul_right (D^4) (show 2≤a by omega)
    omega
  rw [one,mul_one] at eq
  rw [one,one_mul] at top low
  rw [one] at rel pos
  obtain ⟨q,r⟩ := rel
  have qp : 0<q := Nat.pos_of_mul_pos_left (r ▸ pos)
  have q1 : q=1 := by
    by_contra ne
    have t := Nat.mul_le_mul_left R (show 2≤q by omega)
    omega
  rw [q1,mul_one] at r
  have en : N = 3*D + (D^2+4*D+6)*D^2 := by nlinarith only [r,eq,hn]
  have dn2 := (pow_dvd_pow D (by decide : 2≤3)).trans dn
  rw [en] at dn2
  have div : D^2∣3*D := (Nat.dvd_add_left (dvd_mul_left _ _)).mp dn2
  rw [sq] at div
  have z := Nat.dvd_of_mul_dvd_mul_right (show 0<D by omega) div
  have t := Nat.le_of_dvd (by decide : 0<3) z
  omega

theorem strict_height (large : 1000<X) (d : 32≤D) (big : D^4<N) (dn : D^3∣N)
    (hn : N+1=h) (form : V+N=h*X^2) (rd : R∣N^4) (c : R≡D [MOD h])
    (l : h+D≤R) (e : R*V=D*N^4) : X^24≤2^28*h^23 := by
  have ph : 0<h := by omega
  obtain ⟨a,w⟩ := (Nat.modEq_iff_dvd' (by omega)).mp c.symm
  have ap : 0<a := Nat.pos_of_mul_pos_left (by omega : 0<h*a)
  have eq : R=h*a+D := by omega
  have rel : R∣(a+D)^4 := by
    have g : R.gcd N ∣ a+D := by
      have z := Nat.dvd_sub (Nat.gcd_dvd_left R N)
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_right R N) a)
      rwa [show R-N*a=a+D by rw [eq,←hn,add_mul,one_mul];omega] at z
    apply dvd_trans _ (pow_dvd_pow_of_dvd g 4)
    rw [←Nat.pow_gcd_pow]
    exact Nat.dvd_gcd (dvd_pow_self _ (by decide)) rd
  have da := strict_width d big dn hn ap eq rel
  have ha : h*a≤R := by omega
  have cubic : h≤16*a^3 := by
    apply Nat.le_of_mul_le_mul_right _ ap
    calc
      _ ≤ (a+D)^4 := ha.trans (Nat.le_of_dvd (by positivity) rel)
      _ ≤ (2*a)^4 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
  have ax : a*X^2≤2*D*h^2 := by
    have u : h*X^2≤2*V := by
      have f := Nat.mul_le_mul_left h (Nat.pow_le_pow_left (show 2≤X by omega) 2)
      omega
    apply Nat.le_of_mul_le_mul_left _ (show 0<h^2 by positivity)
    calc
      h^2*(a*X^2) = h*a*(h*X^2) := by ring
      _ ≤ R*(2*V) := Nat.mul_le_mul ha u
      _ = 2*(R*V) := by ring
      _ = 2*D*N^4 := by rw [e];ring
      _ ≤ 2*D*h^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)
      _ = _ := by ring
  have six : X^6≤2^7*D^3*h^5 := by
    apply Nat.le_of_mul_le_mul_left _ ph
    calc
      _ ≤ 16*a^3*X^6 := Nat.mul_le_mul_right _ cubic
      _ = 16*(a*X^2)^3 := by ring
      _ ≤ 16*(2*D*h^2)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ax _)
      _ = _ := by ring
  calc
    X^24 = (X^6)^4 := by ring
    _ ≤ (2^7*D^3*h^5)^4 := Nat.pow_le_pow_left six _
    _ = 2^28*(D^4)^3*h^20 := by ring
    _ ≤ 2^28*h^3*h^20 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    _ = _ := by ring

theorem strict_descent (large : 1000<X) (d : 32≤D) (big : D^4<N) (dn : D^3∣N)
    (hn : N+1=h) (form : V+N=h*X^2) (co : D.Coprime R) (rd : R∣N^4)
    (c : R≡D [MOD h]) (l : h+D≤R) (e : R*V=D*N^4) : X^48≤2^56*h^49 := by
  -- Coprimality is retained only to match the original descent interface.
  have _ := co
  have q := strict_height large d big dn hn form rd c l e
  calc
    X^48 = (X^24)^2 := by ring
    _ ≤ (2^28*h^23)^2 := Nat.pow_le_pow_left q _
    _ = 2^56*h^46 := by ring
    _ ≤ 2^56*h^49 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))

#print axioms strict_descent

end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator
