import Match.ConcentratedSupportPower

/-! # The cofactor at a centre supported on two primes -/

set_option autoImplicit false
set_option exponentiation.threshold 400
namespace ErdosWoods.Three

/-- A prime that grows by a factor of at least three in its valuation
cannot be the only simple prime of X at a sufficiently large centre.
No primality assumption on the cofactor base is needed. -/
theorem cofactor_one_of_jump {x y p q e m : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^324≤x+1) (hp : p.Prime)
    (shape : x+1=p^e*q^m)
    (jump : (x+1).factorization p=1 → 3≤(y+1).factorization p) : m=1 := by
  by_contra ne
  have only (r : ℕ) (pr : r.Prime) (one : (x+1).factorization r=1) :
      3≤(y+1).factorization r := by
    have dx := Nat.dvd_of_factorization_pos (by omega : (x+1).factorization r≠0)
    rw [shape] at dx
    rcases pr.dvd_mul.mp dx with da|db
    · have eq := (Nat.prime_dvd_prime_iff_eq pr hp).mp (pr.dvd_of_dvd_pow da)
      subst r
      exact jump one
    have low : 2≤m := by
      by_contra! h
      rw [show m=0 by omega,pow_zero] at db
      exact pr.not_dvd_one db
    have sq : r^2 ∣ x+1 := by
      rw [shape]
      exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd (pr.dvd_of_dvd_pow db) 2).trans
        (pow_dvd_pow _ low)) _
    have := (pr.pow_dvd_iff_le_factorization (by omega : x+1≠0)).mp sq
    omega
  have cut := singlePart_skipped lt same div (fun r pr hr => (show 2<(y+1).factorization r from only r pr hr).ne')
  have nontriv : singlePart (y+1) ≠ 1 := by
    intro one
    rw [one,one_pow,mul_one] at cut
    exact high.not_gt cut
  obtain ⟨r,pr,one,last⟩ := singlePart_witness (by omega) (by omega)
    (same 1 (by decide)) (div 1 (by decide)) nontriv
  have := only r pr one
  omega

theorem selected_cofactor_one {x y p q e m : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^324≤x+1)
    (hp : p.Prime) (_hq : q.Prime) (_ep : 0<e) (shape : x+1=p^e*q^m)
    (sel : 10*(x+1).factorization p≤(y+1).factorization p) : m=1 := by
  exact cofactor_one_of_jump lt same div high hp shape (fun _ => by omega)

#print axioms cofactor_one_of_jump
#print axioms selected_cofactor_one
end ErdosWoods.Three
