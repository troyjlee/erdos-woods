module

public import Grid.Comparison.CRTPrimes
public import Grid.Comparison.FourSearch

/-!
# Testing an entire CRT leaf by gcds

For a squarefree support `w` covering the filtered primes, the quotient
of the two gcds in `excess` retains at least the truncated valuations
needed at every prime. The whole block gives an upper bound by
subadditivity of the positive part of the excess. The four separate
evaluations recover the tighter estimate when needed.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.CRT

private theorem excess_bounds {t N w n : ℕ}
    (hw : Squarefree w) (hn : 0 < n) (ht : t ≤ N) (cap : n ≤ 2^N) :
    0 < excess t N w n ∧
      ∀ q : ℕ, q.Prime → q ∣ w → n.factorization q - t ≤ (excess t N w n).factorization q := by
  let s := Nat.gcd n w
  have hs : 0 < s := Nat.gcd_pos_of_pos_left _ hn
  have dv : Nat.gcd n (s^t) ∣ Nat.gcd n (s^N) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (pow_dvd_pow s ht))
  change 0 < Nat.gcd n (s^N) / Nat.gcd n (s^t) ∧
      ∀ q : ℕ, q.Prime → q ∣ w →
        n.factorization q - t ≤ (Nat.gcd n (s^N) / Nat.gcd n (s^t)).factorization q
  refine ⟨Nat.div_pos (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hn) dv)
    (Nat.gcd_pos_of_pos_left _ hn), ?_⟩
  intro q hq hd
  have le : n.factorization q ≤ N :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp <|
      (Nat.pow_le_pow_left hq.two_le _).trans <|
        (Nat.le_of_dvd hn ((hq.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl)).trans cap
  have low := hq.factorization_pos_of_dvd hw.ne_zero hd
  have hi := (Nat.squarefree_iff_factorization_le_one hw.ne_zero).mp hw q
  by_cases z : n.factorization q = 0
  · simp [z]
  have one : s.factorization q = 1 := by
    rw [show s = Nat.gcd n w from rfl, Nat.factorization_gcd hn.ne' hw.ne_zero,
      Finsupp.inf_apply]
    omega
  rw [Nat.factorization_div dv, Finsupp.tsub_apply,
    Nat.factorization_gcd hn.ne' (pow_pos hs N).ne',
    Nat.factorization_gcd hn.ne' (pow_pos hs t).ne',
    Finsupp.inf_apply, Finsupp.inf_apply, Nat.factorization_pow, Nat.factorization_pow,
    Finsupp.smul_apply, Finsupp.smul_apply, one, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  omega

private theorem prod_lower {S : Finset ℕ} {v : ℕ → ℕ} {n : ℕ}
    (hn : 0 < n) (h : ∀ q ∈ S, v q ≤ n.factorization q) :
    ∏ q ∈ S, q ^ v q ≤ n := by
  apply Nat.le_of_dvd hn
  calc
    _ ∣ ∏ q ∈ S, q ^ n.factorization q :=
      Finset.prod_dvd_prod_of_dvd _ _ fun q hq => pow_dvd_pow q (h q hq)
    _ ∣ ∏ q ∈ S ∪ n.primeFactors, q ^ n.factorization q :=
      Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left
    _ = ∏ q ∈ n.primeFactors, q ^ n.factorization q := by
      symm
      apply Finset.prod_subset Finset.subset_union_right
      intro q _ hq
      have hz : n.factorization q = 0 := by
        by_contra hp
        exact hq (by simpa using Finsupp.mem_support_iff.mpr hp)
      rw [hz,pow_zero]
    _ = n := Nat.prod_factorization_pow_eq_self hn.ne'

private theorem supports {a p w : ℕ}
    (small : ∀ q : ℕ, q.Prime → q ≤ p → q ∣ w)
    (factor : ∀ q : ℕ, q.Prime → q ∣ a → q ∣ w) :
    ∀ q ∈ testedPrimes a p, Nat.Prime q ∧ q ∣ w := by
  intro q hq
  rcases Finset.mem_union.mp hq with ha | hp
  · obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp ha
    exact ⟨pr,factor q pr dv⟩
  · obtain ⟨le,pr⟩ := Finset.mem_filter.mp hp
    exact ⟨pr,small q pr (Nat.le_of_lt_succ (Finset.mem_range.mp le))⟩

theorem passes_sound {a p g y w : ℕ} (pf : Prefix g y a p)
    (hy : 0 < y) (cap : y + 3 ≤ 2^(16*g))
    (hw : Squarefree w) (small : ∀ q : ℕ, q.Prime → q ≤ p → q ∣ w)
    (factor : ∀ q : ℕ, q.Prime → q ∣ a → q ∣ w)
    (ok : passes g w y = true) : D (g-1) y ≤ y := by
  let f := excess (g-1) (64*g) w
  let B := y*(y+1)*((y+2)*(y+3))
  have ht : g-1 ≤ 64*g := by omega
  have hp := supports small factor
  change (Nat.ble (f B) y ||
    Nat.ble (f y * f (y+1) * (f (y+2)*f (y+3))) y) = true at ok
  rw [Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq] at ok
  rw [← pf.exact_test hy]
  unfold testedProduct
  rcases ok with all | each
  · have upper : B ≤ 2^(64*g) := by
      calc
        _ ≤ (y+3)^4 := by
          unfold B
          rw [show (y+3)^4 = (y+3)*(y+3)*((y+3)*(y+3)) by ring]
          gcongr <;> omega
        _ ≤ (2^(16*g))^4 := Nat.pow_le_pow_left cap 4
        _ = _ := by rw [← pow_mul, show 16*g*4 = 64*g by omega]
    obtain ⟨pos, h⟩ := excess_bounds hw (show 0 < B by unfold B; positivity) ht upper
    apply le_trans _ all
    rw [Finset.prod_comm]
    simp_rw [Finset.prod_pow_eq_pow_sum]
    apply prod_lower pos
    intro q hq
    apply le_trans _ (h q (hp q hq).1 (hp q hq).2)
    unfold B
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul hy.ne' (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Finsupp.add_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
    omega
  · calc
      _ ≤ ∏ i ∈ Finset.range 4, f (y+i) := by
        apply Finset.prod_le_prod
        intro i hi
        have bound' : y+i ≤ 2^(64*g) :=
          (show y+i ≤ y+3 by have := Finset.mem_range.mp hi; omega).trans
            (cap.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
        obtain ⟨pos,h⟩ := excess_bounds hw (by omega : 0 < y+i) ht bound'
        exact prod_lower pos fun q hq => h q (hp q hq).1 (hp q hq).2
      _ = _ := by simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, add_zero, mul_assoc]
      _ ≤ _ := each

end ErdosWoods.Comparison.Four.CRT
