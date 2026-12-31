import Three.BeneluxQuarticSharp

/-!
# Quartic descent at smaller heights

The exact relation for V bounds a(X²−1) by 2h². Thus, as soon as
X ≥ 2¹⁷, the second quotient b must exceed 32. We can then use
h² ≤ 2a³ independently of the original lower threshold on a.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1000

namespace ErdosWoods.Three.Benelux.Dividing.Tenth

open Quartic

private theorem close {N R X V h a : ℕ} (hn : N+1=h) (form : V+N=h*X^2)
    (e : R*V=2*N^4) (r : R=2+h*a) (xp : 2^17≤X) : 100*(a*X^2) ≤ 201*h^2 := by
  have hp : 0<h := by omega
  have xl : 201 ≤ X^2 := (by decide : 201≤((2:ℕ)^17)^2).trans (Nat.pow_le_pow_left xp 2)
  have hx := Nat.mul_le_mul_left h xl
  have vm' : 200*(h*X^2)≤201*V := by omega
  apply le_of_mul_le_mul_left _ (show 0<2*h^2 by positivity)
  calc
    _ = (h*a)*(200*(h*X^2)) := by ring
    _ ≤ R*(201*V) := Nat.mul_le_mul (by omega) vm'
    _ = 201*(R*V) := by ring
    _ ≤ 201*(2*h^4) := by
      rw [e]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    _ = _ := by ring

private theorem not_small {X A b h a : ℕ} (xp : 2^17≤X) (ap : 0<a) (bp : 0<b)
    (odd : Nat.Coprime 2 b) (dd : A ∣ (b-4+(4-b))^4) (y : A=8+a*b)
    (small : 100*(a*X^2) ≤ 201*h^2) (hb : 4*(h*b) ≤ 5*a^2) : 32<b := by
  have tab : ∀ k : Fin 33, 0<k.val → k.val%2=1 →
      5025*(k.val-4+(4-k.val))^12 < 1600*((2:ℕ)^17)^2*k.val^5 := by decide +kernel
  by_contra! le
  have no : ¬2 ∣ b := fun h => (by decide : (2:ℕ)≠1) (odd.eq_one_of_dvd h)
  have tt : 5025*(b-4+(4-b))^12 < 1600*((2:ℕ)^17)^2*b^5 :=
    tab ⟨b,by omega⟩ bp (by change b%2=1;omega)
  have pos : 0<b-4+(4-b) := by omega
  have bq := Nat.le_of_dvd (show 0 < (b-4+(4-b))^4 by positivity) dd
  have lb : a*b ≤ (b-4+(4-b))^4 := by omega
  apply tt.not_ge
  apply le_of_mul_le_mul_left _ ap
  calc
    _ ≤ a*(1600*X^2*b^5) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left xp _)))
    _ = (100*(a*X^2))*(16*b^5) := by ring
    _ ≤ 201*h^2*(16*b^5) := Nat.mul_le_mul_right _ small
    _ = 201*b^3*(4*(h*b))^2 := by ring
    _ ≤ 201*b^3*(5*a^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
    _ = a*(5025*(a*b)^3) := by ring
    _ ≤ a*(5025*((b-4+(4-b))^4)^3) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lb _))
    _ = _ := by ring

theorem quartic_height {N R X V h : ℕ} (hn : N+1=h) (form : V+N=h*X^2)
    (co : Nat.Coprime 2 R) (dv : R∣N^4) (c : R≡2 [MOD h])
    (l : h+2≤R) (e : R*V=2*N^4) (xp : 2^17≤X) : X^6 ≤ 17*h^4 := by
  obtain ⟨a,ar⟩ := (Nat.modEq_iff_dvd' (by omega : 2≤R)).mp c.symm
  have r : R=2+h*a := by omega
  have ap : 0<a := Nat.pos_of_mul_pos_left (by omega : 0<h*a)
  have hp : 0<h := by omega
  have u := close hn form e r xp
  have large : 65536 < h := by
    by_contra! le
    have a1 := Nat.le_mul_of_pos_left (X^2) ap
    have xs := Nat.pow_le_pow_left xp 2
    have hs := Nat.pow_le_pow_left le 2
    omega
  have t : 8<a := by
    have g : R.gcd N ∣ a+2 := by
      have w := Nat.dvd_sub (Nat.gcd_dvd_left R N)
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_right R N) a)
      rwa [show R-N*a=a+2 by rw [r,←hn,add_mul,one_mul];omega] at w
    have v := Nat.le_of_dvd (show 0<(a+2)^4 by positivity) (fourth_shift dv g)
    by_contra! le
    have m := Nat.pow_le_pow_left (show a+2≤10 by omega) 4
    omega
  obtain ⟨A,b,w,y,bp,cA,cb⟩ := first_turn hn co dv r t
  have big : 64≤a := by
    by_contra! le
    have h1 := Nat.le_mul_of_pos_right a bp
    have cmp : h*a^2≤16*a^4 := by
      calc
        _ = h*a*a := by ring
        _ ≤ R*A := Nat.mul_le_mul (by omega) (by omega)
        _ = (a+2)^4 := w.symm
        _ ≤ (2*a)^4 := Nat.pow_le_pow_left (by omega) _
        _ = _ := by ring
    rw [show 16*a^4=16*a^2*a^2 by ring] at cmp
    have lb := le_of_mul_le_mul_right cmp (show 0<a^2 by positivity)
    have m := Nat.pow_le_pow_left le.le 2
    omega
  have hb := hb_bound r big w y
  have dd := second_dvd (dvd_of_mul_left_eq _ w.symm) y cA
  have q := square_bound ap (second_turn (not_small xp ap bp cb dd y u hb) dd y cb) hb
  apply le_of_mul_le_mul_right _ (show 0<100^3*h^2 by positivity)
  calc
    _ ≤ X^6*(100^3*(2*a^3)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ q)
    _ = 2*(100*(a*X^2))^3 := by ring
    _ ≤ 2*(201*h^2)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u _)
    _ = 2*201^3*h^6 := by ring
    _ ≤ 17*100^3*h^6 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

theorem quartic_size {N R X V h T Z : ℕ} (hn : N+1=h) (form : V+N=h*X^2)
    (co : Nat.Coprime 2 R) (dv : R∣N^4) (c : R≡2 [MOD h])
    (l : h+2≤R) (e : R*V=2*N^4) (lim : h^3 < T*X)
    (large : 2^17≤Z) (bd : 17^3*T^4 < Z^14) : X<Z := by
  by_contra! xp
  have xl := large.trans xp
  have x0 : 0<X := by omega
  have q := quartic_height hn form co dv c l e xl
  have z : X^18 ≤ 17^3*T^4*X^4 := by
    calc
      _ = (X^6)^3 := by ring
      _ ≤ (17*h^4)^3 := Nat.pow_le_pow_left q _
      _ = 17^3*(h^3)^4 := by ring
      _ ≤ 17^3*(T*X)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lim.le _)
      _ = _ := by ring
  have high := bd.trans_le (Nat.pow_le_pow_left xp _)
  have bad := Nat.mul_lt_mul_of_pos_right high (show 0<X^4 by positivity)
  rw [←pow_add,show 14+4=18 by decide] at bad
  exact bad.not_ge z

theorem quartic_low {N R X V h : ℕ} (hn : N+1=h) (form : V+N=h*X^2)
    (co : Nat.Coprime 2 R) (dv : R∣N^4) (c : R≡2 [MOD h])
    (l : h+2≤R) (e : R*V=2*N^4) (lim : h^3 < 2^62*X) :
    X<2^19 ∧ h<2^27 := by
  have u : X<2^19 := quartic_size hn form co dv c l e lim (by decide) (by decide +kernel)
  refine ⟨u,?_⟩
  by_contra! ge
  exact lim.not_ge ((Nat.mul_le_mul_left _ u.le).trans
    ((by decide +kernel : (2:ℕ)^62*2^19≤(2^27)^3).trans (Nat.pow_le_pow_left ge _)))

#print axioms quartic_low

end ErdosWoods.Three.Benelux.Dividing.Tenth
