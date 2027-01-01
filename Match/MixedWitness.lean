import Match.MixedCofactor

/-! # The forced odd prime in a mixed quotient -/
set_option autoImplicit false
set_option exponentiation.threshold 500
namespace ErdosWoods.Three
open Benelux

/-- Above the step cutoff, either a simple prime stays simple or
an odd prime outside the chosen power steps from one to two. -/
theorem mixed_odd_step {x y p j W : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (jump : 2≤j)
    (v : y+1=(x+1)*(p^j*W)) (big : 2^311≤x+1) (absent : singlePart (y+1)=1) :
    ∃ r : ℕ, r.Prime ∧ r≠p ∧ r≠2 ∧ (x+1).factorization r=1 ∧
      (y+1).factorization r=2 ∧ W.factorization r=1 := by
  have ne : matchedLayer (x+1) (y+1) 1 2 ≠ 1 := by
    intro h
    have u := match_simple_step lt same div
    rw [absent,h,one_pow,one_mul,one_pow,mul_one] at u
    exact big.not_gt u
  obtain ⟨r,pr,a,b⟩ := Mixed.layer_hit ne
  have odd : r≠2 := by
    intro eq
    subst r
    have dx := Nat.dvd_of_factorization_pos (by omega : (x+1).factorization 2≠0)
    have dy : 4∣y+1 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : y+1≠0)).mpr
      (show 2≤(y+1).factorization 2 by omega)
    have := odd_pair_mod_eight (by omega : x%2=1) (by omega : y%2=1)
      (same 0 (by decide)) (same 2 (by decide))
    have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : x+1≠0)).mp
      (by omega : 2^2∣x+1)
    omega
  refine ⟨r,pr,?_,odd,a,b,?_⟩ <;>
    have wp := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
      (show 0<(x+1)*(p^j*W) by omega)) <;>
    rw [v,Nat.factorization_mul (by omega) (mul_ne_zero (pow_ne_zero _ hp.ne_zero) wp.ne'),
      Finsupp.add_apply,a,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) wp.ne',
      Finsupp.add_apply,hp.factorization_pow] at b
  · intro eq
    rw [eq,Finsupp.single_eq_same] at b
    omega
  by_cases eq : r=p
  · rw [eq,Finsupp.single_eq_same] at b
    omega
  rw [Finsupp.single_eq_of_ne eq] at b
  omega

#print axioms mixed_odd_step
end ErdosWoods.Three
