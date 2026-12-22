module

public import Grid.Comparison.Screen
public import Grid.Comparison.ScreenCompute

/-!
# Verification of the small-prime products

The product through a cutoff can be constructed by a gcd test at each
successive integer. Only these short checks are needed to certify the
constant products used in the search.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Screen

private def build : ℕ → ℕ
  | 0 => 1
  | n+1 => bif Nat.beq ((n+1).gcd (build n)) 1 then (n+1) * build n else build n

structure Wheel (k M : ℕ) : Prop where
  sq : Squarefree M
  mem : ∀ p : ℕ, p.Prime → (p ∣ M ↔ p ≤ k)

private theorem build_spec (n : ℕ) : Wheel n (build n) := by
  induction n with
  | zero =>
    refine ⟨squarefree_one, fun p hp => ?_⟩
    exact iff_of_false hp.not_dvd_one (by have := hp.two_le; omega)
  | succ n ih =>
    simp only [build, Bool.cond_eq_ite, Nat.beq_eq]
    split
    next hg =>
      have hco : Nat.Coprime (n+1) (build n) := Nat.coprime_iff_gcd_eq_one.mpr hg
      refine ⟨(Nat.squarefree_mul hco).mpr ⟨?_, ih.sq⟩, ?_⟩
      · refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp h => ?_
        have lt : p ≤ n := by
          have := (Nat.mul_le_mul_left p hp.two_le).trans (Nat.le_of_dvd (Nat.succ_pos n) h)
          have := hp.two_le
          omega
        have d := Nat.dvd_gcd ((dvd_mul_right p p).trans h) ((ih.mem p hp).mpr lt)
        exact hp.not_dvd_one (hg ▸ d)
      · intro p hp
        rw [hp.dvd_mul, ih.mem p hp]
        constructor
        · rintro (h|h)
          · exact Nat.le_of_dvd (Nat.succ_pos n) h
          · omega
        · intro h
          rcases Nat.eq_or_lt_of_le h with e|lt
          · left
            rw [e]
          · exact Or.inr (by omega)
    next hg =>
      refine ⟨ih.sq, ?_⟩
      intro p hp
      rw [ih.mem p hp]
      refine ⟨fun h => by omega, ?_⟩
      intro h
      rcases Nat.eq_or_lt_of_le h with e|lt
      · subst p
        by_contra bad
        exact hg (Nat.coprime_iff_gcd_eq_one.mp (hp.coprime_iff_not_dvd.mpr
          (fun d => bad ((ih.mem _ hp).mp d))))
      · omega

set_option maxRecDepth 20000 in
theorem full_wheel : Wheel 3600 wheel := by
  rw [show wheel = build 3600 by decide +kernel]
  exact build_spec _

theorem small_wheel : Wheel 212 wheel213 := by
  rw [show wheel213 = build 212 by decide +kernel]
  exact build_spec _

theorem radical_squarefree (n : ℕ) : Squarefree (rad n) := by
  unfold rad
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq ne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
      (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr ne)
  · exact fun _ hp => (Nat.prime_of_mem_primeFactors hp).prime.squarefree

end ErdosWoods.Comparison.Four.Screen
