import Three.BeneluxEdgeRange

/-!
# Excluding the two shortest odd-centre differences

When the exterior cofactor is 2 or 6, an odd centre forces the compressed
gap to exceed it by at least 25. A shorter difference would have to be
9 or 18. In the first case the centre equation fails modulo 27. In the
second the opposite quotient would be a power of seven congruent to
five modulo eight.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Descent
open Reduced Shared

private theorem seven_mod (n : ℕ) : 7^n % 8 = 1 ∨ 7^n % 8 = 7 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with e|e <;> rw [e] <;> decide

private theorem no_twenty {x H : ℕ} (odd : Odd x) (oddH : Odd H) (dx : 3 ∣ x)
    (d : rad (1+x*(H*20)) ∣ 42) : False := by
  let u := 1+x*(H*20)
  have um : u = 1+4*((x*H)*5) := by unfold u; ring
  have h8 : u%8 = 5 := by
    have h := Nat.odd_iff.mp ((odd.mul oddH).mul (by decide : Odd (5:ℕ)))
    omega
  have n3 : ¬3 ∣ u := by
    have e : 3 ∣ x*(H*20) := dvd_mul_of_dvd_left dx _
    unfold u
    omega
  have power : u = 7^u.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro q hq dq
    have dr : q ∣ rad u := Finset.dvd_prod_of_mem id
      (Nat.mem_primeFactors.mpr ⟨hq,dq,by omega⟩)
    have f : q ∣ 2*(3*7) := dr.trans d
    rcases hq.dvd_mul.mp f with h|h
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h
      subst q
      omega
    rcases hq.dvd_mul.mp h with h|h
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h
      subst q
      exact False.elim (n3 dq)
    exact (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp h
  have r := seven_mod u.primeFactorsList.length
  rw [←power] at r
  omega

private theorem no_eleven {x L : ℕ} (first : L*2+1=x^2)
    (d : 27 ∣ L*11+1) : False := by
  have q : 27 ∣ 2 * (L*11+1) := dvd_mul_of_dvd_right d _
  have m : (11*x^2)%27=9 := by omega
  have no : ∀ i : Fin 27, 11*i.val^2%27 ≠ 9 := by decide
  apply no ⟨x%27,Nat.mod_lt _ (by decide)⟩
  change 11*(x%27)^2%27 = 9
  rw [Nat.mul_mod,Nat.pow_mod,Nat.mod_mod,← Nat.pow_mod,← Nat.mul_mod]
  exact m

theorem Centre.twenty_five {x y L t H E : ℕ} (c : Centre x y L t E)
    (hx : 0 < x) (div : x ∣ y)
    (jt : Jump x y (spread t E)) (odd : Odd x) (oddH : Odd H)
    (other : rad (1+x*(H*E)) ∣ t+2*E) (ht : t=2 ∨ t=6) :
    t+25 ≤ E := by
  have g := Nat.gcd_eq_left div
  have f : L*t+1=x^2 := by
    apply Nat.eq_of_mul_eq_mul_left hx
    have a := c.first
    rw [g] at a
    rw [mul_add,mul_one,←mul_assoc, a,←pow_succ']
  have nine := jt.nine odd
  obtain ⟨p,hp,dp,up,val⟩ := jt
  have ox := Nat.odd_iff.mp odd
  have p3 : 3 ≤ p := by
    have := hp.two_le
    by_contra! n
    rw [show p=2 by omega] at dp
    omega
  have exp := hp.factorization_pos_of_dvd hx.ne' dp
  have pd : p^2 ∣ spread t E := (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
  have pne : p ≠ 4 := by rintro rfl;exact (by decide : ¬Nat.Prime 4) hp
  by_contra! low
  have d : spread t E < 25 := by unfold spread;omega
  have pe : p=3 := by
    by_contra! ne
    have := (Nat.pow_le_pow_left (by omega : 5≤p) 2).trans
      (Nat.le_of_dvd (by omega : 0<spread t E) pd)
    omega
  subst p
  have t2 : t=2 := by
    have q : 3 ∣ x^2 := dvd_pow dp (by decide)
    rcases ht with h|h
    · exact h
    rw [h] at f
    omega
  subst t
  have choices : E=11 ∨ E=20 := by
    unfold spread at nine pd
    norm_num at pd
    omega
  rcases choices with rfl|rfl
  · have yx : y=x*(L*11+1) := by rw [←c.second,g];ring
    have e := congrArg (fun n : ℕ => n.factorization 3) yx
    rw [Nat.factorization_mul hx.ne' (by positivity),Finsupp.add_apply] at e
    exact no_eleven f ((Nat.prime_three.pow_dvd_iff_le_factorization
      (by positivity : L*11+1 ≠ 0)).mpr (show 3 ≤ (L*11+1).factorization 3 by omega))
  · exact no_twenty odd oddH dp other

#print axioms Centre.twenty_five
end ErdosWoods.Three.Benelux.Descent
