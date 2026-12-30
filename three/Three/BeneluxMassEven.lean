import Three.BeneluxMassOdd

/-! # The common divisor in the even case

The regular branch gives gcd 1. On a trace orbit the common divisor is
exactly the trace parameter Z and hence its 105th power is bounded by
both complementary factors. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Mass
open Shared

private theorem trace_gcd {X V B : ℕ} (pr : V*B=X^8) (tr : Trace X V B) (dx : 8∣X)
    (hx : 1<X) : (V.gcd B)^105≤V ∧ (V.gcd B)^105≤B := by
  obtain ⟨Z,p,_,_,_,_,e,_,_,v,w⟩ := tr.bounds157 dx
  have high : 1<X^2 := by nlinarith
  zify [high.le] at e
  have gd : V.gcd B ∣ Z := by
    have d : V.gcd B ∣ X^4 := by
      apply (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
      rw [←pow_mul,show 4*2=8 by decide,←pr,sq]
      exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have t : (↑(V.gcd B):ℤ)∣ (X:ℤ)^4 := by exact_mod_cast d
    have s : (↑(V.gcd B):ℤ)∣(V:ℤ)+B := by
      exact_mod_cast dvd_add (Nat.gcd_dvd_left V B) (Nat.gcd_dvd_right V B)
    have u : (↑(V.gcd B):ℤ)∣Z*((X:ℤ)^2-1)^2 :=
      (dvd_add_right (dvd_mul_of_dvd_right t 2)).mp (e ▸ s)
    have z : (↑(V.gcd B):ℤ) ∣ Z := by
      convert dvd_sub (dvd_mul_of_dvd_left u (1+2*(X:ℤ)^2))
        (dvd_mul_of_dvd_left t ((Z:ℤ)*((X:ℤ)^2*2-3))) using 1
      ring
    exact_mod_cast z
  have h := Nat.pow_le_pow_left (Nat.le_of_dvd p gd) 105
  exact ⟨h.trans v,h.trans w⟩

theorem even_gcd {x y s V B : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (mid : y+1=(x+1)*V) (r : x+2∣y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (even : Even s)
    (c : (x+1)^9=(y+1)*B) (pr : V*B=(x+1)^8) :
    (V.gcd B)^105≤V ∧ (V.gcd B)^105≤B := by
  rcases even_factors hx lt same l mid r gap even c with
      ⟨R,S,rp,rs,xs,co,v,w⟩|⟨R,S,rp,rs,xs,co,w,v⟩|⟨dx,tr⟩
  · have p : Nat.Coprime (R^8) (S^8) := (co.pow_left _).pow_right _
    rw [v,w,p.gcd_eq_one,one_pow]
    exact ⟨Nat.one_le_pow _ _ (by omega),Nat.one_le_pow _ _ (by omega)⟩
  · have p : Nat.Coprime (S^8) (R^8) := (co.symm.pow_left _).pow_right _
    rw [v,w,p.gcd_eq_one,one_pow]
    exact ⟨Nat.one_le_pow _ _ (by omega),Nat.one_le_pow _ _ (by omega)⟩
  rcases tr with t|t
  · exact trace_gcd pr t dx (by omega)
  rw [Nat.gcd_comm]
  exact (trace_gcd ((mul_comm _ _).trans pr) t dx (by omega)).symm

private theorem even_lower {X V B H : ℕ} (_high : 1000≤X) (lo : X^2<V)
    (gv : (V.gcd B)^105≤V) (hp : 0<H) (d : V∣H^4*B^27) :
    X<H^4 := by
  have vp : 0<V := by omega
  have gp := Nat.gcd_pos_of_pos_left B vp
  have b := (Nat.le_of_dvd (by positivity) (restrict d)).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_dvd hp (Nat.gcd_dvd_right V H)) 4))
  have small : V≤(H^4)^2 := by
    apply Nat.le_of_mul_le_mul_right _ vp
    rw [←sq]
    have g := Nat.pow_le_pow_left b 2
    rw [mul_pow,←pow_mul (V.gcd B)] at g
    exact g.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right gp (by decide)).trans gv))
  exact lt_of_not_ge fun u => lo.not_ge (small.trans (Nat.pow_le_pow_left u 2))

theorem even_cost {X V B : ℕ} (high : 1000≤X) (prod : V*B=X^8)
    (lv : X^2<V) (lb : X^2<B)
    (g : (V.gcd B)^105≤V ∧ (V.gcd B)^105≤B) :
    (V.gcd B)^15<2^30*X^4 ∧
    ∀ H : ℕ, 0<H → (V∣H^4*B^27 ∨ B∣H^4*V^27) → X<2^175*H^8 := by
  have xp : 0<X := by omega
  have gp := Nat.gcd_pos_of_pos_left B (show 0<V by omega)
  constructor
  · have a := Nat.mul_le_mul g.1 g.2
    rw [prod,←sq,show 8=4*2 by decide,pow_mul] at a
    have h : (V.gcd B)^105 ≤ X^4 := le_of_not_gt fun bad =>
      a.not_gt (Nat.pow_lt_pow_left bad (by decide))
    exact lt_of_le_of_lt ((Nat.pow_le_pow_right gp (by decide : 15≤105)).trans h)
      (by have p := pow_pos xp 4;omega)
  intro H hp hd
  have t : X<H^4 := by
    rcases hd with d|d
    · exact even_lower high lv g.1 hp d
    exact even_lower high lb (by rw [Nat.gcd_comm];exact g.2) hp d
  exact lt_of_lt_of_le (t.trans_le (Nat.pow_le_pow_right hp (by decide : 4≤8)))
    (Nat.le_mul_of_pos_left _ (by positivity))

#print axioms even_gcd
#print axioms even_cost
end ErdosWoods.Three.Benelux.Dividing.Nine.Mass
