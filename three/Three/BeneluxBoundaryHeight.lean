import Three.BeneluxBoundaryWidth
import Three.BeneluxFifthHeight

/-! # Two descents when D has a square factor -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Boundary

variable {X V N h D R p δ s a : ℕ}

private theorem second_step (ph : 0<h) (dh : D^4≤h) (sm : δ≤2)
    (ax : 100*(a*X^2)≤101*δ*D*h^2) (quad : 2*h≤5*a^2) : X^8≤2^8*h^7 := by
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
    X^8 = (X^4)^2 := by ring
    _ ≤ (16*D^2*h^3)^2 := Nat.pow_le_pow_left four 2
    _ = 2^8*h^6*D^4 := by ring
    _ ≤ 2^8*h^6*h := Nat.mul_le_mul_left _ dh
    _ = _ := by ring

theorem heights (large : 1000<X) (choice : δ=1 ∨ δ=2) (hn : N+δ=h) (hs : h≤s)
    (form : δ*V+N=h*X^2) (co : D.Coprime R) (cp : h.Coprime δ)
    (dv : R∣N^4) (c : R≡δ^4*D [MOD h]) (l : h+δ^4*D≤R) (e : R*V=D*N^4)
    (dp : 0<D) (dn : D^3∣N) (big : D^4<N) (sh : h<2^36)
    (pl : 2≤p) (pd : p^2∣D)
    (firstBound : X^48≤2^80*s^49 → X<2^32 ∧ s<2^29)
    (lastBound : X^8≤2^8*s^7 → X<2^22 ∧ s<2^24) :
    X<2^22 ∧ h<2^24 := by
  have ph : 0<h := by omega
  have np : 0<N := by omega
  have dh : D^4≤h := by omega
  have du : D<512 := by
    by_contra! bad
    exact sh.not_ge ((Nat.pow_le_pow_left bad 4).trans dh)
  obtain ⟨a,w⟩ := (Nat.modEq_iff_dvd' (by omega)).mp c.symm
  have ap : 0<a := by by_contra! lo;rw [show a=0 by omega,mul_zero] at w;omega
  have eq : R=h*a+δ^4*D := by omega
  have ha : h*a≤R := by omega
  obtain ⟨⟨A,rel⟩,ca⟩ := second_quotient hn eq dv cp co
  have cmp := wide dp du pl pd choice cp ap np dn hn dh eq rel ca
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
  have step := Fifth.descent ph dh ax cubic
  have ss := (firstBound (step.trans
    (Nat.mul_le_mul (by rw [show 80=56+24 by decide,pow_add]
                        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 24))
      (Nat.pow_le_pow_left hs _)))).2
  have up : D<160 := by
    by_contra! bad
    exact ss.not_ge ((by decide : (2:ℕ)^29≤160^4).trans
      ((Nat.pow_le_pow_left bad 4).trans (dh.trans hs)))
  have aa := tall dp up pl pd choice cp ap np dn hn (by omega) eq rel ca
  have quad : 2*h≤5*a^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<a^2 by positivity)
    calc
      _ = 2*(h*a*a) := by ring
      _ ≤ 2*(R*A) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ha aa)
      _ ≤ 5*a^4 := tight
      _ = _ := by ring
  obtain ⟨xx,sl⟩ := lastBound ((second_step ph dh (by omega) ax quad).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 7)))
  exact ⟨xx,hs.trans_lt sl⟩

#print axioms heights
end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Boundary
