import Three.BeneluxResidual

/-!
# Comparing the two endpoint gcds directly

Give a column the fourth power of its gcd, doubled if the larger
entry is divisible by four. The two scores cannot tie in a matching
triple. This yields a test with no division by the reduced gap.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared
open Reduced

def weight (t : ℕ) := if 4 ∣ t then 2 else 1

def score (s t : ℕ) := weight t * (s.gcd t)^4

private theorem no_double {u v : ℕ} (hu : 0 < u) : 2*u^4 ≠ v^4 := by
  intro eq
  have h := congrArg (fun t : ℕ => t.factorization 2) eq
  simp only [Nat.factorization_mul (by decide : 2 ≠ 0) (pow_pos hu 4).ne',
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    Nat.prime_two.factorization_self] at h
  omega

theorem score_eq {a b c d : ℕ} (ha : 0 < a) (hc : 0 < c)
    (eq : score a b = score c d) : a.gcd b = c.gcd d := by
  have p := Nat.gcd_pos_of_pos_left b ha
  have q := Nat.gcd_pos_of_pos_left d hc
  unfold score weight at eq
  apply (Nat.pow_left_inj (by decide : 4 ≠ 0)).mp
  split_ifs at eq
  · exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) eq
  · exact (no_double (v:=c.gcd d) p (by simpa using eq)).elim
  · exact (no_double (v:=a.gcd b) q (by simpa using eq.symm)).elim
  · simpa using eq

theorem score_obstruction {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) :
    score x y < score (x+2) (y+2) ∨ score (x+2) (y+2) < score x y := by
  have xp : 0 < x := by omega
  apply lt_or_gt_of_ne
  intro eq
  apply oddGcd_ne xp (by omega : 2 < y) (same 0 (by decide)) (same 2 (by decide))
  unfold oddGcd
  rw [score_eq xp (by omega) eq]

/-- A pair suffices if both outer comparisons point inwards. -/
theorem score_sufficient
    (test : ∀ a b : ℕ, 1 < a → a < b → 6 ∣ b-a →
      a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
      score (a+2) (b+2) ≤ score a b ∧ score (a-1) (b-1) ≤ score (a+1) (b+1)) :
    ∀ x y : ℕ, (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → x = y := by
  apply of_ordered
  intro x y hx lt hy same
  have a : x.primeFactors = y.primeFactors := same 0 (by decide)
  have b := same 1 (by decide)
  have c := same 2 (by decide)
  obtain ⟨p,pr,d⟩ := Nat.exists_prime_and_dvd (show y ≠ 1 by omega)
  have dd := Nat.dvd_of_mem_primeFactors (a.symm.subset
    (Nat.mem_primeFactors.mpr ⟨pr,d,by omega⟩))
  have h := pr.one_lt.trans_le (Nat.le_of_dvd hx dd)
  have six := gap_six hx same
  rcases score_obstruction h lt same with l|r
  · exact l.not_ge (test x y h lt six a b).1
  exact r.not_ge (test (x+1) (y+1) (by omega) (by omega) (by simpa using six) b c).2

#print axioms score_eq
#print axioms score_obstruction
#print axioms score_sufficient

end ErdosWoods.Three.Benelux.Shared
