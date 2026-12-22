module

public import Grid.Comparison.CRTTable
public import Grid.Comparison.FourPrefix
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Completeness of the prime table and the cutoff support

Every composite at most 46167 has a prime factor at most 214. A small
bitset and the primorial through 211 thus suffice to check all entries
of the table and to rule out primes in its gaps.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.CRT

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem small : ∀ q : Fin 215, (prime q = true ↔ q.val.Prime) ∧
    (q.val.Prime → q.val ∣ wheel) := by decide +kernel

private theorem fac : wheel ∣ Nat.factorial 211 := by decide +kernel

theorem prime_iff {q : ℕ} : prime q = true ↔ q.Prime ∧ q ≤ bound := by
  by_cases low : q < 215
  · exact (small ⟨q,low⟩).1.trans (and_iff_left (show q ≤ bound by unfold bound; omega)).symm
  have e : Nat.ble q 211 = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; omega
  simp only [prime, e, Bool.cond_false, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
  constructor
  · rintro ⟨hi,h⟩
    refine ⟨?_,hi⟩
    by_contra nope
    have facsmall : q.minFac < 215 := by
      by_contra! ge
      have le := (Nat.pow_le_pow_left ge 2).trans
        ((Nat.minFac_sq_le_self (show 0 < q by omega) nope).trans hi)
      exact (by decide : ¬215^2 ≤ bound) le
    have hf := Nat.minFac_prime (show q ≠ 1 by omega)
    have dvd := Nat.dvd_gcd (Nat.minFac_dvd q) ((small ⟨q.minFac,facsmall⟩).2 hf)
    exact hf.not_dvd_one (h ▸ dvd)
  · rintro ⟨hp,hi⟩
    exact ⟨hi,hp.coprime_iff_not_dvd.mpr fun h =>
      (by omega : ¬ q ≤ 211) (hp.dvd_factorial.mp (h.trans fac))⟩

theorem gap_sound {q a n : ℕ} (h : gap a n = true) (lo : a ≤ q) (hi : q < a+n) :
    prime q ≠ true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (!prime (a+n) && gap a n) = true at h
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    by_cases eq : q = a+n
    · subst q
      simpa only [Bool.not_eq_true, Bool.not_eq_true'] using h₁
    · exact ih h₂ (by omega)

theorem window {i : ℕ} (hi : i < count) :
    prime (atIndex i) = true ∧ atIndex i < atIndex (i+1) ∧
    gap (atIndex i+1) (atIndex (i+1)-(atIndex i+1)) = true := by
  suffices ∀ n, windows n = true → i < n →
      prime (atIndex i) = true ∧ atIndex i < atIndex (i+1) ∧
      gap (atIndex i+1) (atIndex (i+1)-(atIndex i+1)) = true from this _ table hi
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro ok hn
    change (prime (atIndex n) && Nat.ble (atIndex n+1) (atIndex (n+1)) &&
        gap (atIndex n+1) (atIndex (n+1)-(atIndex n+1)) && windows n) = true at ok
    simp only [Bool.and_eq_true,Nat.ble_eq] at ok
    by_cases h : i = n
    · subst i
      exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2⟩
    · exact ih ok.2 (by omega)

theorem prime_at {i : ℕ} (hi : i < count) : (atIndex i).Prime :=
  (prime_iff.mp (window hi).1).1

theorem at_mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ count) : atIndex i ≤ atIndex j := by
  induction j with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; exact le_rfl
  | succ j ih =>
    obtain h | h := Nat.eq_or_lt_of_le h
    · exact h ▸ le_rfl
    · exact (ih (by omega) (by omega)).trans (window hj).2.1.le

theorem index_of {q n : ℕ} (hq : q.Prime) (h : q < atIndex n) (hn : n ≤ count) :
    ∃ i < n, atIndex i = q := by
  induction n with
  | zero => rw [lower] at h; exact (hq.two_le.not_gt h).elim
  | succ n ih =>
    obtain lt | eq | gt := lt_trichotomy q (atIndex n)
    · obtain ⟨i,hi,e⟩ := ih lt (by omega)
      exact ⟨i,by omega,e⟩
    · exact ⟨n, Nat.lt_succ_self n, eq.symm⟩
    · have bound' := at_mono hn le_rfl
      rw [sentinel] at bound'
      exact (gap_sound (q := q) (window hn).2.2 gt (by omega)
        (prime_iff.mpr ⟨hq, by omega⟩)).elim

theorem index_bounded {q : ℕ} (hq : q.Prime) (hi : q ≤ bound) :
    ∃ i < count, atIndex i = q :=
  index_of hq (by rw [sentinel]; omega) le_rfl

theorem lcm_squarefree {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  have pa := Nat.pos_of_ne_zero ha.ne_zero
  have pb := Nat.pos_of_ne_zero hb.ne_zero
  rw [Nat.squarefree_iff_factorization_le_one (Nat.lcm_pos pa pb).ne']
  intro p
  rw [Nat.factorization_lcm ha.ne_zero hb.ne_zero,Finsupp.sup_apply]
  exact sup_le ((Nat.squarefree_iff_factorization_le_one ha.ne_zero).mp ha p)
    ((Nat.squarefree_iff_factorization_le_one hb.ne_zero).mp hb p)

theorem through_squarefree {n : ℕ} (hn : n ≤ count) : Squarefree (through n) := by
  induction n with
  | zero => exact squarefree_one
  | succ n ih =>
    exact lcm_squarefree (Nat.prime_iff.mp (prime_at hn)).squarefree (ih (by omega))

theorem through_dvd {n i : ℕ} (hi : i < n) : atIndex i ∣ through n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [through]
    by_cases eq : i = n
    · subst i; exact Nat.dvd_lcm_left _ _
    · exact (ih (by omega)).trans (Nat.dvd_lcm_right _ _)

theorem small_dvd {n q : ℕ} (hn : n < count) (hq : q.Prime) (h : q ≤ atIndex n) :
    q ∣ through (n+1) := by
  obtain ⟨i,hi,rfl⟩ := index_of hq (h.trans_lt (window hn).2.1) hn
  exact through_dvd hi

end ErdosWoods.Comparison.Four.CRT
