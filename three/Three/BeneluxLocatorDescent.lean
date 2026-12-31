import Three.BeneluxLocatorPowers

/-!
# A height descent for a large prime power at the center

Under V⁷ ∣ X⁶⁰ we have D¹⁴ ∣ N⁴. Since R ∣ N⁴, gcd(D,R)=1
and R>N, this gives D¹⁴<N³. For even X a prime with valuation
ratio above 19/2 at 2 will force D≥16. In that range the lower
bound on N already gives a≥D without a finite search.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator

variable {X V N h δ D R a B : ℕ}

theorem power_gap (form : δ*V+N=h*X^2) (np : 0<N) (cap : V^7∣X^60)
    (e : R*V=D*N^4) (co : D.Coprime R) (rd : R∣N^4) (nr : N<R) (dp : 1<D) :
    V^2∣N^9 ∧ (¬V∣N^4) ∧ D^14<N^3 := by
  have dt : V.gcd (X^2) ∣ N := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left V (X^2)) δ)).mpr
    rw [form];exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have vd : V^14∣N^60 := by
    have f : V^14∣(X^2)^60 := by
      rw [←pow_mul,mul_comm 2,pow_mul,show 14=7*2 by decide,pow_mul]
      exact pow_dvd_pow_of_dvd cap 2
    exact (Nat.dvd_gcd (pow_dvd_pow V (by decide : 14≤60)) f).trans
      (by rw [Nat.pow_gcd_pow];exact pow_dvd_pow_of_dvd dt 60)
  have dn : D^14∣N^4 := by
    apply (co.pow 14 14).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_right (by positivity : 0<N^56)
    rw [show D^14*N^56=(D*N^4)^14 by ring,←e,mul_pow,
      mul_assoc (R^14),←pow_add,show 4+56=60 by decide]
    exact Nat.mul_dvd_mul (dvd_refl _) vd
  have big : D^14<N^3 := by
    have rn := (co.pow_left 14).mul_dvd_of_dvd_of_dvd dn rd
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le N)
    calc
      D^14*N < D^14*R := Nat.mul_lt_mul_of_pos_left nr (by positivity)
      _ ≤ N^4 := Nat.le_of_dvd (by positivity) rn
      _ = _ := by ring
  refine ⟨?_,?_,big⟩
  · apply (Nat.pow_dvd_pow_iff (by decide : 7≠0)).mp
    rw [←pow_mul,←pow_mul]
    exact vd.trans (pow_dvd_pow _ (by decide))
  · intro bad
    have vp : 0<V := Nat.pos_of_mul_pos_left (e.symm ▸ (by positivity : 0<D*N^4))
    have dr : D∣R := by
      apply Nat.dvd_of_mul_dvd_mul_right vp
      rw [e]
      exact Nat.mul_dvd_mul (dvd_refl _) bad
    exact dp.ne' (co.eq_one_of_dvd dr)

private theorem wide_two (d : 16≤D) (big : D^14<N^3) (hn : N+1=h)
    (ap : 0<a) (eq : R=h*a+D) (rel : R∣(a+D)^4) : D≤a := by
  have lb : 6*D^4 < N := by
    by_contra! small
    apply big.not_ge
    calc
      _ ≤ (6*D^4)^3 := Nat.pow_le_pow_left small 3
      _ = 216*D^12 := by ring
      _ ≤ D^2*D^12 := Nat.mul_le_mul_right _
        ((by decide : 216≤(16:ℕ)^2).trans (Nat.pow_le_pow_left d _))
      _ = _ := by ring
  have u := Nat.le_of_dvd (show 0<(a+D)^4 by positivity) rel
  by_contra! small
  have ha : h*a≤R := by omega
  have four : a≤2 := by
    by_contra! ge
    have q := (ha.trans u).trans (Nat.pow_le_pow_left (show a+D≤2*D by omega) 4)
    rw [mul_pow] at q
    have := Nat.mul_le_mul_left h (show 3≤a by omega)
    omega
  have t : 4*(a+D)≤5*D := by omega
  have p : 4^4*R≤5^4*D^4 := by
    rw [←mul_pow]
    exact (Nat.mul_le_mul_left _ u).trans (by rw [←mul_pow];exact Nat.pow_le_pow_left t _)
  have := Nat.le_mul_of_pos_right h ap
  omega

theorem eighth_descent (large : 1000<X) (d : 16≤D) (big : D^14<N^3) (hn : N+1=h)
    (form : V+N=h*X^2) (co : D.Coprime R) (rd : R∣N^4) (c : R≡D [MOD h])
    (l : h+D≤R) (e : R*V=D*N^4) :
    X^48≤2^56*h^49 := by
  have ph : 0<h := by omega
  obtain ⟨a,w⟩ := (Nat.modEq_iff_dvd' (by omega)).mp c.symm
  have ap : 0<a := by by_contra! lo;rw [show a=0 by omega,mul_zero] at w;omega
  have eq : R=h*a+D := by omega
  have rel : R∣(a+D)^4 := by
    have q := (second_quotient hn (by simpa using eq : R=h*a+1^4*D) rd (by simp) co).1
    simpa using q
  have da := wide_two d big hn ap eq rel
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
  have dh : D^8≤h^3 := (Nat.pow_le_pow_right (by omega : 0<D) (by decide : 8≤14)).trans
    (big.le.trans (Nat.pow_le_pow_left (by omega) 3))
  calc
    X^48 = (X^6)^8 := by ring
    _ ≤ (2^7*D^3*h^5)^8 := Nat.pow_le_pow_left six _
    _ = 2^56*(D^8)^3*h^40 := by ring
    _ ≤ 2^56*(h^3)^3*h^40 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dh _))
    _ = _ := by ring

#print axioms power_gap
#print axioms eighth_descent
end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator
