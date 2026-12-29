import Three.BeneluxEdgeThirteen

/-!
# A uniform factor nineteen at 2-parts smaller than eight

If t=2, a difference in [25,36) with an exact even valuation at
an odd prime must be 25. The centre identity then fails modulo 125.
At an odd initial term the predecessor is a multiple of p²q, and
we have already ruled out 12.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Descent
open Reduced Shared

theorem Centre.thirty_eight {x y L E : ℕ} (c : Centre x y L 2 E)
    (hx : 0 < x) (div : x ∣ y) (jt : Jump x y (spread 2 E))
    (odd : Odd x) (lo : 27 ≤ E) : 38 ≤ E := by
  by_contra! hi
  obtain ⟨p,hp,dp,up,val⟩ := jt
  have ox := Nat.odd_iff.mp odd
  have p3 : 3 ≤ p := by
    have := hp.two_le
    by_contra! n
    rw [show p=2 by omega] at dp
    omega
  have exp := hp.factorization_pos_of_dvd hx.ne' dp
  rw [show spread 2 E=E-2 by unfold spread;omega] at val
  have pd : p^2 ∣ E-2 := (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
  have pne : p ≠ 4 := by rintro rfl;exact (by decide : ¬Nat.Prime 4) hp
  have small : p < 6 := by
    by_contra! ne
    have := (Nat.pow_le_pow_left ne 2).trans (Nat.le_of_dvd (by omega : 0<E-2) pd)
    omega
  rcases (show p=3 ∨ p=5 by omega) with rfl|rfl
  · norm_num at pd
    rw [show E-2=3^3 by omega,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hp.factorization_self] at val
    omega
  norm_num at pd
  have g := Nat.gcd_eq_left div
  have f : L*2+1=x^2 := by
    apply Nat.eq_of_mul_eq_mul_left hx
    have a := c.first
    rw [g] at a
    rw [mul_add,mul_one,←mul_assoc,a,←pow_succ']
  have yx : y=x*(L*27+1) := by rw [←c.second,g,show E=27 by omega];ring
  have e := congrArg (fun n : ℕ => n.factorization 5) yx
  rw [Nat.factorization_mul hx.ne' (by positivity),Finsupp.add_apply] at e
  have d : 125 ∣ L*27+1 := (hp.pow_dvd_iff_le_factorization
    (by positivity : L*27+1 ≠ 0)).mpr (show 3 ≤ (L*27+1).factorization 5 by omega)
  have m : 27*x^2 % 125=25 := by omega
  have no : ∀ i : Fin 125, 27*i.val^2%125 ≠ 25 := by decide
  apply no ⟨x%125,Nat.mod_lt _ (by decide)⟩
  change 27*(x%125)^2%125=25
  rw [Nat.mul_mod,Nat.pow_mod,Nat.mod_mod,←Nat.pow_mod,←Nat.mul_mod]
  exact m

theorem odd_nineteen {a b : ℕ} (ha : 1 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (l : a ∣ b) (r : a+1 ∣ b+1) (odd : Odd a)
    (bad : oddGcd a b < upperG a b) : 19*(a+2) ≤ gap a b := by
  obtain ⟨E,p,q,eq,_,hp,_,hq,ne,d⟩ := odd_plural ha lt left right l r odd bad
  have big := odd_fourteen ha lt left right l r odd bad
  rw [eq,mul_comm 14] at big
  have lo := Nat.le_of_mul_le_mul_left big (by omega : 0<a+2)
  rw [eq,mul_comm 19]
  apply Nat.mul_le_mul_left
  by_contra! hi
  have p2 := hp.two_le
  have q2 := hq.two_le
  have pe : p=2 := by
    by_contra! n
    have := (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 3≤p) 2) q2).trans
      (Nat.le_of_dvd (by omega : 0<E-1) d)
    omega
  subst p
  have nq : q ≠ 4 := by rintro rfl;exact (by decide : ¬Nat.Prime 4) hq
  have := Nat.le_of_dvd (by omega : 0<E-1) d
  have qe : q=3 := by omega
  subst q
  norm_num at d
  omega

#print axioms Centre.thirty_eight
#print axioms odd_nineteen
end ErdosWoods.Three.Benelux.Descent
