import Three.BeneluxTenthNormalized

/-!
# The quartic descent for defects three and four

Write R = ha + δ⁴D. Since gcd(R,N) divides a + δ³D, we get a second
quotient A = (a + δ³D)⁴/R. Reducing modulo a gives A ≡ δ⁸D³. The height
bounds force this residue to be less than a, while coprimality rules out
equality with A. Thus A ≥ a and the original cubic bound on h becomes
quadratic.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 4000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth

theorem second_quotient {N R h δ D a : ℕ} (hn : N+δ=h)
    (eq : R=h*a+δ^4*D) (dv : R∣N^4) (cp : h.Coprime δ) (co : D.Coprime R) :
    R ∣ (a+δ^3*D)^4 ∧ a.Coprime (δ^4*D) := by
  have cn : N.Coprime δ := by rwa [←hn,Nat.coprime_add_self_left] at cp
  have cr : δ.Coprime R := (cn.symm.pow_right 4).of_dvd_right dv
  have cc : (δ^4*D).Coprime R := (cr.pow_left 4).mul_left co
  have f : R.gcd N ∣ δ*a+δ^4*D := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right R N) a)).mpr
    rw [←add_assoc,←add_mul,hn,←eq]
    exact Nat.gcd_dvd_left _ _
  have g : R.gcd N ∣ a+δ^3*D := by
    apply (cn.of_dvd_left (Nat.gcd_dvd_right R N)).dvd_of_dvd_mul_left
    convert f using 1;ring
  constructor
  · apply dvd_trans _ (pow_dvd_pow_of_dvd g 4)
    rw [←Nat.pow_gcd_pow]
    exact Nat.dvd_gcd (dvd_pow_self R (by decide)) dv
  · rw [eq,Nat.coprime_add_self_right] at cc
    exact cc.symm.of_dvd_left (dvd_mul_left a h)

theorem second_residue {R h δ D a A : ℕ} (eq : R=h*a+δ^4*D)
    (rel : (a+δ^3*D)^4=R*A) (ca : a.Coprime (δ^4*D)) :
    A ≡ δ^8*D^3 [MOD a] := by
  have c₁ : R ≡ δ^4*D [MOD a] := by rw [eq];simp [Nat.ModEq]
  have c₂ : a+δ^3*D ≡ δ^3*D [MOD a] := by simp [Nat.ModEq]
  have cm : A ≡ δ^8*D^3 [MOD a] := by
    apply Nat.ModEq.cancel_left_of_coprime ca.gcd_eq_one
    calc
      δ^4*D*A ≡ R*A [MOD a] := (c₁.mul_right A).symm
      _ ≡ (δ^3*D)^4 [MOD a] := by rw [←rel];exact c₂.pow 4
      _ = δ^4*D*(δ^8*D^3) := by ring
  exact cm

private theorem second_lower {R h δ D a A : ℕ} (eq : R=h*a+δ^4*D)
    (rel : (a+δ^3*D)^4=R*A) (d : 3≤D) (ca : a.Coprime (δ^4*D))
    (lt : δ^8*D^3<a) : a≤A := by
  have cm := second_residue eq rel ca
  by_contra! small
  rw [Nat.ModEq,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt lt] at cm
  have q : a+δ^3*D ≡ a [MOD D] := by simp [Nat.ModEq]
  have caD : a.Coprime D := ca.of_dvd_right (dvd_mul_left _ _)
  have cz : D.Coprime (a+δ^3*D) :=
    (Nat.coprime_iff_gcd_eq_one.mpr (q.gcd_eq.trans caD.gcd_eq_one)).symm
  have div : D∣(a+δ^3*D)^4 := by
    rw [rel,cm]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self D (by decide)) _) _
  have := (cz.pow_right 4).eq_one_of_dvd div
  omega

private theorem quotient_bounds {N R h δ D a V : ℕ} (sm : δ≤2) (hn : N+δ=h)
    (d : 3≤D) (top : D≤4) (high : D^72<N^3) (big : D^73≤V)
    (hr : h≤R) (av : h*a≤R) (rv : R≤(a+δ^3*D)^4) (e : R*V=D*N^4) :
    δ^8*D^3<a ∧ (a+δ^3*D)^4≤2*a^4 ∧ a*V≤4*h^3 := by
  have large : 544^4<N := by
    by_contra! low
    exact high.not_ge ((Nat.pow_le_pow_left low 3).trans
      ((by decide +kernel : ((544:ℕ)^4)^3≤3^72).trans (Nat.pow_le_pow_left d 72)))
  have z : δ^3*D≤32 := Nat.mul_le_mul (Nat.pow_le_pow_left sm 3) top
  have ha : 512≤a := by
    by_contra! low
    exact large.not_ge ((show N≤R by omega).trans
      (rv.trans (Nat.pow_le_pow_left (by omega) 4)))
  have ratio : 16*(a+δ^3*D)≤17*a := by omega
  have tight : 3*(a+δ^3*D)^4≤4*a^4 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<16^4)
    calc
      _ = 3*(16*(a+δ^3*D))^4 := by ring
      _ ≤ 3*(17*a)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ratio 4)
      _ = (3*17^4)*a^4 := by ring
      _ ≤ (16^4*4)*a^4 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  have cubic : 3*h≤4*a^3 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<a by omega)
    calc
      3*h*a = 3*(h*a) := by ring
      _ ≤ 3*(a+δ^3*D)^4 := Nat.mul_le_mul_left _ (av.trans rv)
      _ ≤ 4*a^4 := tight
      _ = 4*a^3*a := by ring
  have cost : a*V≤4*h^3 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<h by omega)
    calc
      h*(a*V) = h*a*V := by ring
      _ ≤ R*V := Nat.mul_le_mul_right _ av
      _ = D*N^4 := e
      _ ≤ 4*h^4 := Nat.mul_le_mul top (Nat.pow_le_pow_left (by omega) 4)
      _ = h*(4*h^3) := by ring
  have growth : 27*V≤256*a^8 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<a by omega)
    calc
      27*V*a = 27*(a*V) := by ring
      _ ≤ 27*(4*h^3) := Nat.mul_le_mul_left _ cost
      _ = 4*(3*h)^3 := by ring
      _ ≤ 4*(4*a^3)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cubic 3)
      _ = 256*a^8*a := by ring
  have b : 16384<a := by
    by_contra! low
    have fail := (Nat.mul_le_mul_left 27 ((Nat.pow_le_pow_left d 73).trans big)).trans
      (growth.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low 8)))
    exact (by decide +kernel : ¬ 27*(3:ℕ)^73≤256*16384^8) fail
  exact ⟨(Nat.mul_le_mul (Nat.pow_le_pow_left sm 8) (Nat.pow_le_pow_left top 3)).trans_lt b,
    by omega,cost⟩

private theorem height_upper {X V N R h δ a D : ℕ}
    (hp : 0<δ) (sm : δ≤2) (hn : N+δ=h) (form : δ*V+N=h*X^2)
    (av : h*a≤R) (e : R*V=D*N^4) (top : D≤4) (np : 0<N)
    (big : 3^73≤V) (ub : h^3<2^163) (lim : h^3<2^98*X) :
    a*h^4≤8*2^196 := by
  have ph : 0<h := by omega
  have hv : h^2≤V := by
    by_contra! bad
    have p : (3^73)^3≤(h^3)^2 := by
      rw [←pow_mul,←pow_mul,show 3*2=2*3 by decide,pow_mul h]
      exact Nat.pow_le_pow_left (big.trans bad.le) 3
    exact (by decide +kernel : ¬ ((3:ℕ)^73)^3≤(2^163)^2)
      (p.trans (Nat.pow_le_pow_left ub.le 2))
  have nx : N≤X^2 := by
    apply Nat.le_of_mul_le_mul_left _ ph
    calc
      h*N ≤ h*h := Nat.mul_le_mul_left h (by omega)
      _ ≤ V := by rwa [←pow_two]
      _ ≤ δ*V+N := (Nat.le_mul_of_pos_left V hp).trans (Nat.le_add_right _ _)
      _ = h*X^2 := form
  have lower : N*X^2≤δ*V := by
    rw [←hn,add_mul] at form
    linarith only [form,nx,Nat.le_mul_of_pos_left (X^2) hp]
  have bound : a*X^2≤8*h^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<N^2 by positivity)
    calc
      N^2*(a*X^2) = a*N*(N*X^2) := by ring
      _ ≤ a*h*(δ*V) := Nat.mul_le_mul (Nat.mul_le_mul_left a (by omega)) lower
      _ = δ*(h*a*V) := by ring
      _ ≤ 2*(R*V) := Nat.mul_le_mul sm (Nat.mul_le_mul_right V av)
      _ = 2*(D*N^4) := by rw [e]
      _ ≤ 2*(4*N^4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ top)
      _ = N^2*(8*N^2) := by ring
      _ ≤ N^2*(8*h^2) := by gcongr;omega
  apply Nat.le_of_mul_le_mul_right _ (show 0<h^2 by positivity)
  calc
    a*h^4*h^2 = a*(h^3)^2 := by ring
    _ ≤ a*(2^98*X)^2 := Nat.mul_le_mul_left a (Nat.pow_le_pow_left lim.le 2)
    _ = 2^196*(a*X^2) := by ring
    _ ≤ 2^196*(8*h^2) := Nat.mul_le_mul_left _ bound
    _ = 8*2^196*h^2 := by ring

theorem quartic_large {X V N R h δ D : ℕ} (hp : 0<δ) (sm : δ≤2) (hn : N+δ=h)
    (form : δ*V+N=h*X^2) (dv : R∣N^4) (c : R≡δ^4*D [MOD h])
    (l : h+δ^4*D≤R) (e : R*V=D*N^4) (d : 3≤D) (top : D≤4)
    (co : D.Coprime R) (cp : h.Coprime δ) (high : D^72<N^3) (big : D^73≤V)
    (ub : h^3<2^163) (lim : h^3<2^98*X) : False := by
  have np : 0<N := by
    by_contra! z
    rw [show N=0 by omega] at high
    simp at high
  obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' (show δ^4*D≤R by omega)).mp c.symm
  have eq : R=h*a+δ^4*D := by omega
  have ap : 0<a := by
    by_contra! low
    rw [show a=0 by omega,mul_zero] at eq
    omega
  have ⟨q,ca⟩ := second_quotient hn eq dv cp co
  have rv := Nat.le_of_dvd (by positivity) q
  have ⟨lt,tight,cost⟩ := quotient_bounds sm hn d top high big (by omega)
    (show h*a≤R by omega) rv e
  obtain ⟨A,rel⟩ := q
  have aA := second_lower eq rel d ca lt
  have lower : h≤2*a^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<a^2 by positivity)
    calc
      h*a^2 = h*a*a := by ring
      _ ≤ R*A := Nat.mul_le_mul (by omega) aA
      _ = (a+δ^3*D)^4 := rel.symm
      _ ≤ 2*a^4 := tight
      _ = 2*a^2*a^2 := by ring
  have vb : 3^73≤V := (Nat.pow_le_pow_left d 73).trans big
  have upper := height_upper hp sm hn form (a:=a) (by omega) e top np vb ub lim
  have hh : h^9≤(2^45)^9 := by
    calc
      h^9 = h*h^8 := by ring
      _ ≤ 2*a^2*h^8 := Nat.mul_le_mul_right _ lower
      _ = 2*(a*h^4)^2 := by ring
      _ ≤ 2*(8*2^196)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper 2)
      _ ≤ (2^45)^9 := by decide +kernel
  have small : h≤2^45 := by
    by_contra! bad
    exact hh.not_gt (Nat.pow_lt_pow_left bad (by decide))
  have vv : V^2≤32*h^5 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<h by omega)
    calc
      h*V^2 ≤ 2*a^2*V^2 := Nat.mul_le_mul_right _ lower
      _ = 2*(a*V)^2 := by ring
      _ ≤ 2*(4*h^3)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cost 2)
      _ = h*(32*h^5) := by ring
  exact (by decide +kernel : ¬ ((3:ℕ)^73)^2≤32*(2^45)^5)
    ((Nat.pow_le_pow_left vb 2).trans (vv.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small 5))))

#print axioms quartic_large
end ErdosWoods.Three.Benelux.Dividing.Tenth
