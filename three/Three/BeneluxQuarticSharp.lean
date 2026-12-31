import Three.BeneluxQuarticStep

/-!
# Two more quotients at defect two

Write R = ha+2. For large h, the fourth-power divisibilities give
(a+2)⁴ = R A, A = ab+8 and (b−4)⁴ = A B with B ≡ 32 (mod b).
All these quotients are odd. Hence B ≥ b once b ≥ 32, giving a ≤ b².
Combined with hb ≤ 5a²/4, this gives h² ≤ 2a³.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1000

namespace ErdosWoods.Three.Benelux.Dividing.Tenth

namespace Quartic

private theorem odd_factor {m n u : ℕ} (co : Nat.Coprime 2 m) (e : m = 2*u+n) :
    Nat.Coprime 2 n := by
  rw [e, add_comm, Nat.coprime_add_mul_left_right] at co
  exact co

theorem fourth_shift {p q d : ℕ} (dvd : p ∣ q^4)
    (h : p.gcd q ∣ d) : p ∣ d^4 := by
  apply dvd_trans _ (pow_dvd_pow_of_dvd h 4)
  rw [←Nat.pow_gcd_pow]
  exact Nat.dvd_gcd (dvd_pow_self _ (by decide)) dvd

theorem first_turn {N R h a : ℕ} (hn : N+1=h) (co : Nat.Coprime 2 R)
    (dv : R∣N^4) (r : R=2+h*a) (big : 8<a) :
    ∃ A b : ℕ, (a+2)^4=R*A ∧ A=8+a*b ∧ 0<b ∧ Nat.Coprime 2 A ∧ Nat.Coprime 2 b := by
  have ca : Nat.Coprime 2 a := by
    have c : Nat.Coprime 2 (h*a) := odd_factor co (u:=1) (by omega)
    exact c.of_dvd_right (dvd_mul_left _ _)
  have g : R.gcd N ∣ a+2 := by
    have w := Nat.dvd_sub (Nat.gcd_dvd_left R N)
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right R N) a)
    rwa [show R-N*a=a+2 by rw [r,←hn,add_mul,one_mul];omega] at w
  obtain ⟨A,w⟩ := fourth_shift dv g
  have cA : Nat.Coprime 2 A := by
    have u : Nat.Coprime 2 (a+2) := by rwa [Nat.coprime_add_self_right]
    exact (u.pow_right 4).of_dvd_right (by rw [w];exact dvd_mul_left _ _)
  have ma : 2*8 ≡ 2*A [MOD a] := by
    calc
      2*8 = 2^4 := by decide
      _ ≡ (a+2)^4 [MOD a] := (show 2 ≡ a+2 [MOD a] by simp [Nat.ModEq]).pow _
      _ = R*A := w
      _ ≡ 2*A [MOD a] := (show R ≡ 2 [MOD a] by rw [r];simp [Nat.ModEq]).mul_right A
  have modA := Nat.ModEq.cancel_left_of_coprime ca.symm.gcd_eq_one ma
  have lt : 8 < A := by
    by_contra! le
    have h := modA
    rw [Nat.ModEq,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at h
    exact (by decide : (2:ℕ)≠1) (cA.eq_one_of_dvd (by omega))
  obtain ⟨b,x⟩ := (Nat.modEq_iff_dvd' lt.le).mp modA
  have y : A = 8+a*b := by omega
  have cb : Nat.Coprime 2 (a*b) := odd_factor cA (u:=4) (by omega)
  exact ⟨A,b,w,y,Nat.pos_of_mul_pos_left (by omega : 0<a*b),cA,
    cb.of_dvd_right (dvd_mul_left _ _)⟩

theorem second_dvd {a A b : ℕ}
    (w : A ∣ (a+2)^4) (y : A=8+a*b)
    (cA : Nat.Coprime 2 A) : A ∣ (b-4+(4-b))^4 := by
  let g := A.gcd (a+2)
  have co : Nat.Coprime g 2 := (cA.of_dvd_right (Nat.gcd_dvd_left _ _)).symm
  have cross : g ∣ (a+2)*b := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  have ga : g ∣ A := Nat.gcd_dvd_left _ _
  have gb : g ∣ (b-4)+(4-b) := by
    apply co.dvd_of_dvd_mul_left
    rw [y] at ga
    rw [add_mul] at cross
    rcases le_total b 4 with h|h
    · exact (show 8+a*b-(a*b+2*b)=2*(b-4+(4-b)) by omega) ▸ Nat.dvd_sub ga cross
    · exact (show a*b+2*b-(8+a*b)=2*(b-4+(4-b)) by omega) ▸ Nat.dvd_sub cross ga
  exact fourth_shift w gb

theorem second_turn {a A b : ℕ} (small : 32<b)
    (dd : A ∣ (b-4+(4-b))^4) (y : A=8+a*b) (cb : Nat.Coprime 2 b) : a ≤ b^2 := by
  have bp : 0<b := by omega
  rw [Nat.sub_eq_zero_of_le (by omega : 4≤b),add_zero] at dd
  obtain ⟨B,z⟩ := dd
  have m : (b-4)^2 ≡ 16 [MOD b] := by
    calc
      _ ≡ (b-4)^2 + 8*b [MOD b] := by simp [Nat.ModEq]
      _ = b^2+16 := by
        have e : b-4+4=b := by omega
        nlinarith [congrArg (fun t : ℕ => t^2) e]
      _ ≡ 16 [MOD b] := by simp [Nat.ModEq,sq]
  have m4 := m.pow 2
  rw [←pow_mul,show 2*2=4 by rfl,z] at m4
  have cz : Nat.Coprime 2 B := by
    have u : Nat.Coprime 2 (b-4) := odd_factor cb (u:=2) (by omega)
    exact (u.pow_right 4).of_dvd_right (by rw [z];exact dvd_mul_left _ _)
  have mb : 8*B ≡ 8*32 [MOD b] := by
    calc
      _ ≡ A*B [MOD b] := (show 8 ≡ A [MOD b] by rw [y];simp [Nat.ModEq]).mul_right B
      _ ≡ 16^2 [MOD b] := m4
      _ = 8*32 := by decide
  have z0 := Nat.ModEq.cancel_left_of_coprime (cb.pow_left 3).symm.gcd_eq_one mb
  have le : b ≤ B := by
    by_contra! h
    rw [Nat.ModEq,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt small] at z0
    exact (by decide : (2:ℕ)≠1) (cz.eq_one_of_dvd (by omega))
  apply le_of_mul_le_mul_right _ (show 0<b*b by positivity)
  calc
    _ = a*b*b := by ring
    _ ≤ A*B := Nat.mul_le_mul (by omega) le
    _ = (b-4)^4 := z.symm
    _ ≤ b^4 := Nat.pow_le_pow_left (by omega) _
    _ = _ := by ring

theorem hb_bound {R h a A b : ℕ} (r : R=2+h*a) (big : 64≤a)
    (w : (a+2)^4=R*A) (y : A=8+a*b) : 4*(h*b) ≤ 5*a^2 := by
  have ap : 0<a := by omega
  apply le_of_mul_le_mul_right _ (show 0<32^4*a^2 by positivity)
  calc
    _ = 4*32^4 * ((h*a)*(a*b)) := by ring
    _ ≤ 4*32^4 * (R*A) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
    _ = 4*(32*(a+2))^4 := by rw [← w];ring
    _ ≤ 4*(33*a)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 4*33^4*a^4 := by ring
    _ ≤ 5*32^4*a^4 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

theorem square_bound {a b h : ℕ} (ap : 0<a) (q : a≤b^2)
    (hb : 4*(h*b) ≤ 5*a^2) : h^2 ≤ 2*a^3 := by
  apply le_of_mul_le_mul_right _ (show 0<16*a by positivity)
  calc
    _ ≤ h^2 * (16*b^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ q)
    _ = (4*(h*b))^2 := by ring
    _ ≤ (5*a^2)^2 := Nat.pow_le_pow_left hb _
    _ = 25*a^4 := by ring
    _ ≤ 32*a^4 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

end Quartic

open Quartic

theorem quotient_sharp {N R h a : ℕ} (hn : N+1=h) (co : Nat.Coprime 2 R)
    (dv : R∣N^4) (r : R=2+h*a) (big : 32768<a) : h^2 ≤ 2*a^3 := by
  obtain ⟨A,b,w,y,bp,cA,cb⟩ := first_turn hn co dv r (by omega)
  have av : A ∣ (a+2)^4 := dvd_of_mul_left_eq _ w.symm
  have dd := second_dvd av y cA
  have ne : b ≠ 4 := fun eq => (by decide : (2:ℕ)≠1) (cb.eq_one_of_dvd (by omega))
  have dpos : 0 < b-4+(4-b) := by omega
  have bounds := Nat.le_of_dvd (show 0 < (b-4+(4-b))^4 by positivity) dd
  have small : 32 < b := by
    by_contra! h
    by_cases l : b<4
    · have t : A ≤ 4^4 := bounds.trans (Nat.pow_le_pow_left (by omega) 4)
      have u := Nat.le_mul_of_pos_right a bp
      omega
    · have t : A ≤ b^4 := bounds.trans (Nat.pow_le_pow_left (by omega) 4)
      have s : a ≤ b^3 := by
        apply le_of_mul_le_mul_right _ bp
        rw [← pow_succ]
        change a*b ≤ b^4
        omega
      have u := Nat.pow_le_pow_left h 3
      omega
  exact square_bound (by omega) (second_turn small dd y cb) (hb_bound r (by omega) w y)

theorem Quartic.aperture {N R X V h a : ℕ} (hn : N+1=h) (form : V+N=h*X^2)
    (e : R*V=2*N^4) (r : R=2+h*a) (xp : 2 ≤ X) : a*X^2 ≤ 4*h^2 := by
  have hp : 0<h := by omega
  have ne : N≤V := by
    have z := Nat.mul_le_mul_left h (show 2≤X^2 by nlinarith)
    omega
  have av : a*V≤2*h^3 := by
    apply le_of_mul_le_mul_left _ hp
    calc
      _ = (h*a)*V := by ring
      _ ≤ R*V := Nat.mul_le_mul_right _ (by omega)
      _ = 2*N^4 := e
      _ ≤ 2*h^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = a*(V+N) := by rw [form];ring
    _ ≤ a*(V+V) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*(a*V) := by ring
    _ ≤ 2*(2*h^3) := Nat.mul_le_mul_left _ av
    _ = _ := by ring

theorem quartic_sharp {N R X V h : ℕ} (hn : N+1=h) (form : V+N=h*X^2)
    (co : Nat.Coprime 2 R) (dv : R∣N^4) (c : R≡2 [MOD h])
    (l : h+2≤R) (e : R*V=2*N^4) (lim : h^3 < 2^89*X) :
    X<2^27 ∧ h<2^39 := by
  have hp : 0<h := by omega
  have small : X<2^27 := by
    by_contra! xp
    have mid : 2^24 ≤ h := by
      by_contra! sm
      obtain ⟨a,ar⟩ := (Nat.modEq_iff_dvd' (by omega : 2≤R)).mp c.symm
      have r : R=2+h*a := by omega
      have ap : 0<a := Nat.pos_of_mul_pos_left (by omega : 0<h*a)
      have b := aperture hn form e r (by omega)
      have t := Nat.le_mul_of_pos_left (X^2) ap
      have u := Nat.pow_le_pow_left xp 2
      have v := Nat.pow_le_pow_left sm.le 2
      omega
    obtain ⟨a,ap,r,q⟩ := quartic_step (by omega) hn co dv c l
    have u := aperture hn form e r (by omega)
    have big : 32768<a := by
      by_contra! bad
      have top := q.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bad 2))
      have comp : X^4≤128*h^3 := by
        apply le_of_mul_le_mul_right _ hp
        calc
          _ ≤ X^4*(8*a^2) := Nat.mul_le_mul_left _ q
          _ = 8*(a*X^2)^2 := by ring
          _ ≤ 8*(4*h^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u _)
          _ = _ := by ring
      have t := Nat.pow_le_pow_left xp 4
      have v := Nat.pow_le_pow_left top 3
      omega
    have q' := quotient_sharp hn co dv r big
    have b : X^6 ≤ 128*h^4 := by
      apply le_of_mul_le_mul_right _ (show 0<h^2 by positivity)
      calc
        _ ≤ X^6*(2*a^3) := Nat.mul_le_mul_left _ q'
        _ = 2*(a*X^2)^3 := by ring
        _ ≤ 2*(4*h^2)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u _)
        _ = _ := by ring
    have z : X^18 ≤ 2^377 * X^4 := by
      calc
        _ = (X^6)^3 := by ring
        _ ≤ (128*h^4)^3 := Nat.pow_le_pow_left b _
        _ = 128^3*(h^3)^4 := by ring
        _ ≤ 128^3*(2^89*X)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lim.le _)
        _ = _ := by ring
    have high : 2^377 < X^14 := lt_of_lt_of_le (by decide +kernel) (Nat.pow_le_pow_left xp 14)
    have x0 : 0<X := by omega
    have bad := Nat.mul_lt_mul_of_pos_right high (show 0<X^4 by positivity)
    rw [←pow_add,show 14+4=18 by decide] at bad
    exact bad.not_ge z
  refine ⟨small,?_⟩
  by_contra! ge
  exact lim.not_ge ((Nat.mul_le_mul_left _ small.le).trans
    ((by decide +kernel : (2:ℕ)^89*2^27≤(2^39)^3).trans (Nat.pow_le_pow_left ge _)))

#print axioms quartic_sharp
end ErdosWoods.Three.Benelux.Dividing.Tenth
