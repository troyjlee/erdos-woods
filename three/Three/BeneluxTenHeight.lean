import Three.BeneluxTenWidth
import Three.BeneluxTenDivisor
import Three.BeneluxFifthHeight

/-! # Bounding X and h in the strict ten case -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Ten

variable {X V N h D R p δ s a b : ℕ}

private theorem second_step (ph : 0<h) (dh : D^8≤h^3) (sm : δ≤2)
    (ax : 100*(a*X^2)≤101*δ*D*h^2) (quad : 2*h≤5*a^2) : X^16≤2^16*h^15 := by
  have four : X^4≤16*D^2*h^3 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<100^2*(2*h) by positivity)
    calc
      _ = 100^2*X^4*(2*h) := by ring
      _ ≤ 100^2*X^4*(5*a^2) := Nat.mul_le_mul_left _ quad
      _ = 5*(100*(a*X^2))^2 := by ring
      _ ≤ 5*(101*δ*D*h^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ax 2)
      _ = 51005*δ^2*(D^2*h^4) := by ring
      _ ≤ 320000*(D^2*h^4) := Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sm 2)).trans (by decide))
      _ = _ := by ring
  calc
    X^16 = (X^4)^4 := by ring
    _ ≤ (16*D^2*h^3)^4 := Nat.pow_le_pow_left four 4
    _ = 2^16*h^12*D^8 := by ring
    _ ≤ 2^16*h^12*h^3 := Nat.mul_le_mul_left _ dh
    _ = _ := by ring

theorem heights (large : 1000<X) (choice : δ=1 ∨ δ=2) (hn : N+δ=h) (hs : h≤s)
    (form : δ*V+N=h*X^2) (co : D.Coprime R) (cp : h.Coprime δ)
    (dv : R∣N^4) (c : R≡δ^4*D [MOD h]) (l : h+δ^4*D≤R) (e : R*V=D*N^4)
    (dp : 0<D) (dn : (b*D)^2∣N) (big : (b*D)^8<N^3) (bd : b∣D)
    (all : ∀ q : ℕ, q.Prime → q∣D → q∣b) (pl : 2≤p) (pd : p^3∣D) (pb : p∣b)
    (init : X<2^44 ∧ s^3<2^64*X)
    (firstBound : X^48≤2^80*s^49 → X<2^32 ∧ s<2^30) :
    X^16≤2^16*h^15 := by
  have np : 0<N := by by_contra! z;rw [show N=0 by omega] at big;omega
  have ph : 0<h := by omega
  have pos : 0<δ := by omega
  have bp := Nat.pos_of_dvd_of_pos bd dp
  have dz := Nat.le_mul_of_pos_left D bp
  have dh : D^8≤h^3 := (Nat.pow_le_pow_left dz 8).trans
    (big.le.trans (Nat.pow_le_pow_left (by omega) _))
  have s8 := big.trans_le (Nat.pow_le_pow_left (show N≤s by omega) _)
  have lim : b*D≤23171 := by
    by_contra! bad
    have ub : (b*D)^8<2^108 := (s8.trans init.2).trans_le
      ((Nat.mul_le_mul_left _ init.1.le).trans (by decide +kernel))
    exact ub.not_ge ((by decide +kernel : (2:ℕ)^108≤23171^8).trans
      (Nat.pow_le_pow_left bad.le _))
  have db := supported_power dp bp (by omega) all
  have ok := first_ok dp db bd pl pd pb hn cp choice dn lim
  obtain ⟨a,w⟩ := (Nat.modEq_iff_dvd' (by omega)).mp c.symm
  have ap : 0<a := by by_contra! lo;rw [show a=0 by omega,mul_zero] at w;omega
  have eq : R=h*a+δ^4*D := by omega
  have ha : h*a≤R := by omega
  obtain ⟨⟨A,rel⟩,ca⟩ := second_quotient hn eq dv cp co
  have cmp := wide dp bd ap np pos dn hn eq rel ca ok
  have ax := Fifth.cost large hn form ph ha e
  have tight : 2*(R*A)≤5*a^4 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<128)
    calc
      _ = (4*(a+δ^3*D))^4 := by rw [←rel];ring
      _ ≤ (5*a)^4 := Nat.pow_le_pow_left (by omega) _
      _ = 5^4*a^4 := by ring
      _ ≤ (128*5)*a^4 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  have cubic : h≤3*a^3 := by
    apply Nat.le_of_mul_le_mul_right _ ap
    have pa : 0<A := Nat.pos_of_mul_pos_left (rel ▸ (by positivity : 0<(a+δ^3*D)^4))
    exact (ha.trans (Nat.le_mul_of_pos_right _ pa)).trans
      (by linarith only [tight,Nat.zero_le (a^4)])
  have step := Fifth.descent_eight ph dh ax cubic
  have ss := (firstBound (step.trans
    (Nat.mul_le_mul (by rw [show 80=56+24 by decide,pow_add]
                        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 24))
      (Nat.pow_le_pow_left hs _)))).2
  have up : b*D≤2500 := by
    by_contra! bad
    exact s8.not_ge ((Nat.pow_le_pow_left ss.le _).trans
      ((by decide +kernel : ((2:ℕ)^30)^3≤2500^8).trans (Nat.pow_le_pow_left bad.le _)))
  have done := second_ok dp db bd pl pd pb hn cp choice dn up
  have aa := tall (dz.trans up) ap np pos (by omega) dn hn (by omega) eq rel ca done
  have quad : 2*h≤5*a^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<a^2 by positivity)
    calc
      _ = 2*(h*a*a) := by ring
      _ ≤ 2*(R*A) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ha aa)
      _ ≤ 5*a^4 := tight
      _ = _ := by ring
  exact second_step ph dh (by omega) ax quad

#print axioms heights
end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Ten
