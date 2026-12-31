import Three.BeneluxFifthWidth

/-! # The two height improvements for the center cap 48/5 -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1500
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Fifth
variable {X V N h δ D R a s : ℕ}

theorem cost (large : 1000<X) (hn : N+δ=h) (form : δ*V+N=h*X^2)
    (ph : 0<h) (ha : h*a≤R) (e : R*V=D*N^4) :
    100*(a*X^2) ≤ 101*δ*D*h^2 := by
  have u : 100*(h*X^2) ≤ 101*(δ*V) := by
    have b := Nat.mul_le_mul_left h (Nat.pow_le_pow_left (show 11≤X by omega) 2)
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0<h^2 by positivity)
  calc
    _ = h*a*(100*(h*X^2)) := by ring
    _ ≤ R*(101*(δ*V)) := Nat.mul_le_mul ha u
    _ = 101*δ*(R*V) := by ring
    _ = 101*δ*D*N^4 := by rw [e];ring
    _ ≤ 101*δ*D*h^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)
    _ = _ := by ring

theorem descent_eight (ph : 0<h) (dd : D^8≤h^3)
    (ax : 100*(a*X^2)≤101*δ*D*h^2) (cubic : h≤3*a^3) :
    X^48≤2^56*δ^24*h^49 := by
  have six : X^6≤2^7*δ^3*D^3*h^5 := by
    apply Nat.le_of_mul_le_mul_left _ ph
    calc
      h*X^6 ≤ 16*a^3*X^6 := Nat.mul_le_mul_right _ (by omega)
      _ = 16*(a*X^2)^3 := by ring
      _ ≤ 16*(2*δ*D*h^2)^3 := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by linarith only [ax,Nat.zero_le (a*X^2)]) _)
      _ = _ := by ring
  calc
    X^48 = (X^6)^8 := by ring
    _ ≤ (2^7*δ^3*D^3*h^5)^8 := Nat.pow_le_pow_left six _
    _ = 2^56*δ^24*(D^8)^3*h^40 := by ring
    _ ≤ 2^56*δ^24*(h^3)^3*h^40 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dd _))
    _ = _ := by ring

theorem descent (ph : 0<h) (dh : D^4≤h)
    (ax : 100*(a*X^2)≤101*δ*D*h^2) (cubic : h≤3*a^3) :
    X^48≤2^56*δ^24*h^49 := by
  have dd : D^8≤h^3 := by
    by_cases dp : 0<D
    · exact (Nat.pow_le_pow_right dp (by decide : 8≤4*3)).trans
        (by rw [pow_mul];exact Nat.pow_le_pow_left dh _)
    simp [show D=0 by omega]
  exact descent_eight ph dd ax cubic

private theorem refine_even (ph : 0<h) (dh : D^5≤2*h)
    (ax : 100*(a*X^2)≤101*1*D*h^2) (quad : 2*h≤5*a^2) : X^20≤2^10*h^17 := by
  have four : X^4≤3*D^2*h^3 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<100^2*(2*h) by positivity)
    calc
      _ = 100^2*X^4*(2*h) := by ring
      _ ≤ 100^2*X^4*(5*a^2) := Nat.mul_le_mul_left _ quad
      _ = 5*(100*(a*X^2))^2 := by ring
      _ ≤ 5*(101*1*D*h^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ax 2)
      _ = 51005*(D^2*h^4) := by ring
      _ ≤ 60000*(D^2*h^4) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  calc
    X^20 = (X^4)^5 := by ring
    _ ≤ (3*D^2*h^3)^5 := Nat.pow_le_pow_left four _
    _ = 3^5*(D^5)^2*h^15 := by ring
    _ ≤ 3^5*(2*h)^2*h^15 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dh 2))
    _ = 972*h^17 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem heights (large : 1000<X) (choice : δ=1 ∨ δ=2) (hn : N+δ=h) (hs : h≤s)
    (form : δ*V+N=h*X^2) (co : D.Coprime R) (cp : h.Coprime δ)
    (dv : R∣N^4) (c : R≡δ^4*D [MOD h]) (l : h+δ^4*D≤R) (e : R*V=D*N^4)
    (dp : 8≤D) (dn : D^3∣N) (mass : D^40*R^3≤N^12) (sh : h<2^35) (np : 0<N)
    (cases : 8∣D ∨ 27∣D) (even : δ=1 → 2*h=s)
    (firstBound : X^48≤2^80*s^49 → X<2^31 ∧ s<2^29)
    (halve : δ=1 → X^48≤2^56*h^49 → X<2^28 ∧ s^3<2^54*X)
    (lastBound : δ=1 → X^20≤2^10*h^17 → X<2^20 ∧ h<2^23) :
    (X<2^31 ∧ h<2^29) ∧ (8∣D → δ=1 → X<2^20 ∧ h<2^23) := by
  have ph : 0<h := by omega
  have power : D^40<h^9 := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (h^3))
    calc
      _ ≤ D^40*R^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ N^12 := mass
      _ < h^12 := Nat.pow_lt_pow_left (by omega) (by decide)
      _ = _ := by ring
  have du : D<256 := by
    by_contra! bad
    exact (power.trans_le (Nat.pow_le_pow_left sh.le _)).not_ge
      ((by decide +kernel : ((2:ℕ)^35)^9≤256^40).trans (Nat.pow_le_pow_left bad _))
  have dh : 2*D^4≤h := by
    by_contra! bad
    apply power.not_ge
    calc
      _ ≤ (2*D^4)^9 := Nat.pow_le_pow_left bad.le _
      _ = 2^9*D^36 := by ring
      _ ≤ D^4*D^36 := Nat.mul_le_mul_right _ ((by decide : 2^9≤(8:ℕ)^4).trans
        (Nat.pow_le_pow_left dp _))
      _ = _ := by ring
  obtain ⟨a,w⟩ := (Nat.modEq_iff_dvd' (by omega)).mp c.symm
  have ap : 0<a := by by_contra! lo;rw [show a=0 by omega,mul_zero] at w;omega
  have eq : R=h*a+δ^4*D := by omega
  have ha : h*a≤R := by omega
  obtain ⟨⟨A,rel⟩,ca⟩ := second_quotient hn eq dv cp co
  have cmp := wide (by omega) du cases choice ap np dn hn dh eq rel ca
  have ax := cost large hn form ph ha e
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
  have step := descent ph (show D^4≤h by omega) ax cubic
  obtain ⟨sx,ss⟩ := firstBound (step.trans
    (Nat.mul_le_mul (by rw [show 80=56+24 by decide,pow_add]
                        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 24))
      (Nat.pow_le_pow_left hs _)))
  refine ⟨⟨sx,hs.trans_lt ss⟩,?_⟩
  intro eight one
  subst δ
  simp only [one_pow,mul_one] at step
  obtain ⟨xx,lim⟩ := halve rfl step
  have sm : h<2^27 := by
    by_contra! bad
    have q := Nat.mul_le_mul_left (2^54) xx.le
    have w := even rfl
    have z := Nat.pow_le_pow_left (show 2^28≤s by omega) 3
    omega
  have up : D<72 := by
    by_contra! bad
    exact (power.trans_le (Nat.pow_le_pow_left sm.le _)).not_ge
      ((by decide +kernel : ((2:ℕ)^27)^9≤72^40).trans (Nat.pow_le_pow_left bad _))
  have aa := tall (by omega) up eight ap np dn hn sm eq rel ca
  have quad : 2*h≤5*a^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<a^2 by positivity)
    calc
      _ = 2*(h*a*a) := by ring
      _ ≤ 2*(R*A) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ha aa)
      _ ≤ 5*a^4 := tight
      _ = _ := by ring
  have base : 4*D*h≤R := by
    simp only [one_pow,one_mul] at cmp
    rw [mul_comm]
    exact (Nat.mul_le_mul_left h cmp).trans ha
  have d5 : D^5≤2*h := by
    have est : 64*D^43≤h^9 := by
      apply Nat.le_of_mul_le_mul_right _ (show 0<h^3 by positivity)
      calc
        _ = D^40*(4*D*h)^3 := by ring
        _ ≤ D^40*R^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base _)
        _ ≤ N^12 := mass
        _ ≤ h^12 := Nat.pow_le_pow_left (by omega) _
        _ = _ := by ring
    by_contra! bad
    apply (Nat.pow_lt_pow_left bad (by decide : 9≠0)).not_ge
    calc
      _ = D^2*D^43 := by ring
      _ ≤ (2^9*64)*D^43 := Nat.mul_le_mul_right _
        ((Nat.pow_le_pow_left up.le 2).trans (by decide))
      _ = 2^9*(64*D^43) := by ring
      _ ≤ 2^9*h^9 := Nat.mul_le_mul_left _ est
      _ = _ := by ring
  exact lastBound rfl (refine_even ph d5 ax quad)

#print axioms heights
end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Fifth
