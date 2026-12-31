import Three.BeneluxLocatorWidths

/-!
# Twice improving the height using the complementary quotient

The first search gives (a+δ³D)⁴ ≤ 3a⁴, so h ≤ 3a³. Combined with
the spectral inequality this confines the problem to X < 2²⁶.
The second search then gives a ≤ A and hence h ≤ 3a².
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator

variable {X V N h δ D R a s : ℕ}

private theorem cost (large : 1000<X) (sm : δ≤2) (hn : N+δ=h)
    (form : δ*V+N=h*X^2) (ph : 0<h) (ha : h*a≤R) (e : R*V=D*N^4) :
    a*X^2 ≤ 4*D*h^2 := by
  have u : h*X^2 ≤ 4*V := by
    have b := Nat.mul_le_mul_left h (Nat.pow_le_pow_left (show 2≤X by omega) 2)
    have c := Nat.mul_le_mul_right V sm
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0<h^2 by positivity)
  calc
    h^2*(a*X^2) = h*a*(h*X^2) := by ring
    _ ≤ R*(4*V) := Nat.mul_le_mul ha u
    _ = 4*(R*V) := by ring
    _ = 4*D*N^4 := by rw [e];ring
    _ ≤ 4*D*h^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)
    _ = _ := by ring

private theorem descent (ph : 0<h) (hs : h≤s) (bd : D^16<h^3)
    (ax : a*X^2≤4*D*h^2) (cubic : h≤3*a^3) : X^96≤2^160*s^89 := by
  have sixth : X^6≤2^10*D^3*h^5 := by
    apply Nat.le_of_mul_le_mul_left _ ph
    calc
      h*X^6 ≤ 16*a^3*X^6 := Nat.mul_le_mul_right _ (by omega)
      _ = 16*(a*X^2)^3 := by ring
      _ ≤ 16*(4*D*h^2)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ax _)
      _ = _ := by ring
  calc
    X^96 = (X^6)^16 := by ring
    _ ≤ (2^10*D^3*h^5)^16 := Nat.pow_le_pow_left sixth _
    _ = 2^160*(D^16)^3*h^80 := by ring
    _ ≤ 2^160*(h^3)^3*h^80 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bd.le _))
    _ = 2^160*h^89 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)

theorem bounds (large : 1000<X) (choice : δ=1 ∨ δ=2) (hn : N+δ=h) (hs : h≤s)
    (form : δ*V+N=h*X^2) (co : D.Coprime R) (cp : h.Coprime δ)
    (dv : R∣N^4) (c : R≡δ^4*D [MOD h]) (l : h+δ^4*D≤R) (e : R*V=D*N^4)
    (d : 3≤D) (dn : D^4∣N) (big : D^16<N^3) (upper : s^3<2^105)
    (improve : X^96≤2^160*s^89 → X<2^26 ∧ s^3<2^53*X) :
    D≤30 ∧ N<100000000 ∧ X^3<48*D^2*2^53 := by
  have np : 0<N := by by_contra! z;rw [show N=0 by omega] at big;omega
  have ph : 0<h := by omega
  have b := big.trans_le (Nat.pow_le_pow_left (show N≤h by omega) 3)
  have bs := b.trans_le (Nat.pow_le_pow_left hs 3)
  have dd : D<96 := by
    by_contra! bad
    exact (bs.trans upper).not_ge ((by decide +kernel : (2:ℕ)^105≤96^16).trans
      (Nat.pow_le_pow_left bad _))
  have dh : D^5≤h := by
    by_contra! bad
    apply b.not_ge
    exact (Nat.pow_le_pow_left bad.le 3).trans
      (by rw [←pow_mul];exact Nat.pow_le_pow_right (by omega) (by decide))
  obtain ⟨a,w⟩ := (Nat.modEq_iff_dvd' (by omega)).mp c.symm
  have ap : 0<a := by by_contra! lo;rw [show a=0 by omega,mul_zero] at w;omega
  have eq : R=h*a+δ^4*D := by omega
  have ha : h*a≤R := by omega
  obtain ⟨⟨A,rel⟩,ca⟩ := second_quotient hn eq dv cp co
  have cmp := wide d dd choice ap np dn hn dh eq rel ca
  have ax := cost large (by omega) hn form ph ha e
  have tight : R*A≤3*a^4 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<4^4)
    calc
      _ = (4*(a+δ^3*D))^4 := by rw [←rel];ring
      _ ≤ (5*a)^4 := Nat.pow_le_pow_left (by omega) _
      _ = 5^4*a^4 := by ring
      _ ≤ (4^4*3)*a^4 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  have cubic : h≤3*a^3 := by
    apply Nat.le_of_mul_le_mul_right _ ap
    have pa : 0<A := Nat.pos_of_mul_pos_left (rel ▸ (by positivity : 0<(a+δ^3*D)^4))
    exact (ha.trans (Nat.le_mul_of_pos_right _ pa)).trans
      (tight.trans (by apply le_of_eq;ring))
  obtain ⟨sx,lim⟩ := improve (descent ph hs b ax cubic)
  have top : s^3<2^79 := lim.trans_le
    ((Nat.mul_le_mul_left (2^53) sx.le).trans (by decide +kernel))
  have su : s<100000000 := by
    by_contra! bad
    exact top.not_ge ((by decide +kernel : (2:ℕ)^79≤100000000^3).trans
      (Nat.pow_le_pow_left bad _))
  have du : D≤30 := by
    by_contra! bad
    exact (bs.trans top).not_ge ((by decide +kernel : (2:ℕ)^79≤31^16).trans
      (Nat.pow_le_pow_left (show 31≤D by omega) _))
  have aa := tall d (by omega) choice ap np dn hn (by omega) eq rel ca
  have quad : h≤3*a^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<a^2 by positivity)
    calc
      _ = h*a*a := by ring
      _ ≤ R*A := Nat.mul_le_mul ha aa
      _ ≤ 3*a^4 := tight
      _ = _ := by ring
  refine ⟨du,by omega,?_⟩
  have fourth : X^4≤48*D^2*h^3 := by
    apply Nat.le_of_mul_le_mul_left _ ph
    calc
      h*X^4 ≤ 3*a^2*X^4 := Nat.mul_le_mul_right _ quad
      _ = 3*(a*X^2)^2 := by ring
      _ ≤ 3*(4*D*h^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ax 2)
      _ = _ := by ring
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le X)
  calc
    X^3*X = X^4 := by ring
    _ ≤ 48*D^2*h^3 := fourth
    _ < 48*D^2*(2^53*X) := Nat.mul_lt_mul_of_pos_left
      ((Nat.pow_le_pow_left hs 3).trans_lt lim) (by positivity)
    _ = _ := by ring

#print axioms bounds
end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator
