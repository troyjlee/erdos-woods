import Three.BeneluxReverseRatios
import Three.BeneluxTriplePrimes

/-!
# Three decreasing primes under the simultaneous fourth-power conditions

At each position choose a prime minimizing the ratio of its new
multiplicity to its old multiplicity. The mixed fourth-power theorem
ensures that the three chosen primes all lose multiplicity.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Fourths

private theorem choose {X Y : ℕ} (lt : X < Y) (same : X.primeFactors = Y.primeFactors)
    (miss : ¬ X ∣ Y) (pos : 0 < X) :
    ∃ p ∈ X.primeFactors, Y.factorization p < X.factorization p ∧ p^2 ∣ X ∧
      X^(Y.factorization p) ∣ Y^(X.factorization p) := by
  have hi : 1 < X := by
    by_contra! h
    exact miss (by rw [show X = 1 by omega]; exact one_dvd Y)
  obtain ⟨p,mem,h⟩ := ratio_prime (pos.trans lt) hi
  have less : Y.factorization p < X.factorization p := by
    by_contra! low
    exact miss ((Nat.pow_dvd_pow_iff (ratio_pos mem).ne').mp ((pow_dvd_pow _ low).trans h))
  have py := ratio_pos (same.subset mem)
  exact ⟨p,mem,less,((Nat.prime_of_mem_primeFactors mem).pow_dvd_iff_le_factorization pos.ne').mpr
    (by omega),h⟩

private theorem apart {p X i : ℕ} (hp : p.Prime) (ip : 0 < i) (hi : i ≤ 2)
    (a : p^2 ∣ X) (b : p^2 ∣ X+i) : False := by
  have l := Nat.le_of_dvd ip ((Nat.dvd_add_iff_right a).mpr b)
  have r := Nat.pow_le_pow_left hp.two_le 2
  omega

theorem decreasing {x y : ℕ} (hx : 0 < x) (lt : x < y) (high : 2^56 < y)
    (left : x.primeFactors = y.primeFactors)
    (mid : (x+1).primeFactors = (y+1).primeFactors)
    (right : (x+2).primeFactors = (y+2).primeFactors)
    (a : y ∣ x^4) (b : y+1 ∣ (x+1)^4) (c : y+2 ∣ (x+2)^4) :
    ∃ p ∈ x.primeFactors, ∃ q ∈ (x+1).primeFactors, ∃ r ∈ (x+2).primeFactors,
      p ≠ q ∧ q ≠ r ∧ p ≠ r ∧
      y.factorization p < x.factorization p ∧
      (y+1).factorization q < (x+1).factorization q ∧
      (y+2).factorization r < (x+2).factorization r ∧
      (y.factorization p : ℚ)/(4*x.factorization p-y.factorization p) +
      ((y+1).factorization q : ℚ)/(4*(x+1).factorization q-(y+1).factorization q) +
      ((y+2).factorization r : ℚ)/(4*(x+2).factorization r-(y+2).factorization r) <
        if 2 ∣ y then (125:ℚ)/462 else 25/99 := by
  obtain ⟨L,M,R⟩ := Mixed.triple hx lt left mid right
  obtain ⟨p,hp,lp,ap,d⟩ := choose lt left (fun h => L h b) hx
  obtain ⟨q,hq,lq,aq,e⟩ := choose (by omega) mid (fun h => (M h).1 a) (by omega)
  obtain ⟨r,hr,lr,ar,f⟩ := choose (by omega) right (fun h => R h b) (by omega)
  refine ⟨p,hp,q,hq,r,hr,?_,?_,?_,lp,lq,lr,?_⟩
  · rintro rfl
    exact apart (Nat.prime_of_mem_primeFactors hp) (i:=1) (by decide) (by decide) ap aq
  · rintro rfl
    exact apart (Nat.prime_of_mem_primeFactors hq) (i:=1) (by decide) (by decide) aq ar
  · rintro rfl
    exact apart (Nat.prime_of_mem_primeFactors hp) (i:=2) (by decide) (by decide) ap ar
  · exact reverse_ratios hx lt high a b c (ratio_pos hp) (ratio_pos hq) (ratio_pos hr)
      lp.le lq.le lr.le d e f

#print axioms decreasing
end ErdosWoods.Three.Benelux.Fourths
