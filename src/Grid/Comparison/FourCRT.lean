module

public import Grid.Comparison.FourPrefix
public import Mathlib.Data.Nat.ChineseRemainder

/-!
# Assigning the positions of prime powers

The offsets form a finite assignment, with one value in `Fin 4` per distinct
prime. Mathlib's Chinese remainder construction gives a canonical start in
the full modulus. Its residue is characterized by the divisibilities used
in the search.
-/

@[expose] public section

namespace ErdosWoods.Comparison.Four

abbrev Assignment (m : ℕ) := ↥m.primeFactors → Fin 4

def Varied {m : ℕ} (s : Assignment m) : Prop := ∃ q r, s q ≠ s r

def modulus (g m : ℕ) (q : ↥m.primeFactors) : ℕ :=
  q.val ^ (g * m.factorization q.val)

theorem moduli_ne (g m : ℕ) (q : ↥m.primeFactors) (_ : q ∈ m.primeFactors.attach) :
    modulus g m q ≠ 0 :=
  pow_ne_zero _ (Nat.mem_primeFactors.mp q.property).1.ne_zero

theorem moduli_coprime (g m : ℕ) :
    Set.Pairwise (↑m.primeFactors.attach) (Function.onFun Nat.Coprime (modulus g m)) := by
  intro q _ r _ ne
  exact Nat.coprime_pow_primes _ _ (Nat.mem_primeFactors.mp q.property).1
    (Nat.mem_primeFactors.mp r.property).1 (fun eq => ne (Subtype.ext eq))

theorem prod_moduli (g : ℕ) {m : ℕ} (hm : 0 < m) :
    (∏ q ∈ m.primeFactors.attach, modulus g m q) = m ^ g := by
  unfold modulus
  rw [Finset.prod_attach m.primeFactors (fun p => p ^ (g * m.factorization p))]
  simp_rw [Nat.mul_comm g, Nat.pow_mul]
  rw [Finset.prod_pow]
  exact congrArg (fun k : ℕ => k ^ g) (Nat.prod_factorization_pow_eq_self hm.ne')

/-- Expose the mathematical residue computed for an assignment, using
the negative of the offset modulo each prime power. -/
def residue (g : ℕ) {m : ℕ} (s : Assignment m) : ℕ :=
  (Nat.chineseRemainderOfFinset (fun q => modulus g m q - (s q).val) (modulus g m)
    m.primeFactors.attach (moduli_ne g m) (moduli_coprime g m)).val

theorem residue_lt (g : ℕ) {m : ℕ} (s : Assignment m) (hm : 0 < m) :
    residue g s < m ^ g := by
  rw [← prod_moduli g hm]
  exact Nat.chineseRemainderOfFinset_lt_prod _ _ (moduli_ne g m) (moduli_coprime g m)

theorem residue_dvd {g m : ℕ} (hg : 3 ≤ g) (s : Assignment m) (q : ↥m.primeFactors) :
    modulus g m q ∣ residue g s + (s q).val := by
  obtain ⟨hp, hd, hm⟩ := Nat.mem_primeFactors.mp q.property
  have big : 8 ≤ modulus g m q :=
    le_trans (Nat.pow_le_pow_left hp.two_le 3)
      (Nat.pow_le_pow_right hp.pos (hg.trans (Nat.le_mul_of_pos_right _
        (hp.factorization_pos_of_dvd hm hd))))
  have h := (Nat.chineseRemainderOfFinset (fun r => modulus g m r - (s r).val)
    (modulus g m) m.primeFactors.attach (moduli_ne g m) (moduli_coprime g m)).property q
      (Finset.mem_attach _ _)
  have eq := h.add_right (s q).val
  rw [Nat.sub_add_cancel (by omega)] at eq
  exact Nat.modEq_zero_iff_dvd.mp (eq.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))

theorem dvd_of_moduli_dvd {g m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hd : ∀ q : ↥m.primeFactors, modulus g m q ∣ n) : m ^ g ∣ n := by
  refine (Nat.factorization_prime_le_iff_dvd (pow_pos hm g).ne' hn.ne').mp ?_
  intro p hp
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases h : p ∣ m
  · exact (hp.pow_dvd_iff_le_factorization hn.ne').mp
      (hd ⟨p, Nat.mem_primeFactors.mpr ⟨hp, h, hm.ne'⟩⟩)
  · simp [Nat.factorization_eq_zero_of_not_dvd h]

/-- A start already in the residue range is recovered exactly. -/
theorem eq_residue {g m y : ℕ} (hg : 3 ≤ g) (hm : 0 < m)
    (s : Assignment m) (below : y < m^g)
    (hd : ∀ q, modulus g m q ∣ y + (s q).val) : y = residue g s := by
  have hr := residue_lt g s hm
  have unify {u v : ℕ} (lt : u < v) (bound : v < m ^ g)
      (du : ∀ q, modulus g m q ∣ u + (s q).val)
      (dv : ∀ q, modulus g m q ∣ v + (s q).val) : False := by
    have d : m ^ g ∣ v - u := dvd_of_moduli_dvd hm (by omega) fun q => by
      simpa only [Nat.add_sub_add_right] using Nat.dvd_sub (dv q) (du q)
    have := Nat.le_of_dvd (by omega : 0 < v - u) d
    omega
  rcases lt_trichotomy y (residue g s) with lt | eq | gt
  · exact (unify lt hr hd (residue_dvd hg s)).elim
  · exact eq
  · exact (unify gt below (residue_dvd hg s) hd).elim

theorem Prefix.assignment {g a p y : ℕ} (h : Prefix g y a p) (hg : 3 ≤ g) (hy : 0 < y) :
    ∃ s : Assignment (a*p), Varied s ∧ y = residue g s := by
  have ha := h.lower
  have hp := h.prime
  have hm : 0 < a * p := Nat.mul_pos (by omega) hp.pos
  have each (q : ↥(a*p).primeFactors) : ∃ i : Fin 4, modulus g (a*p) q ∣ y + i.val := by
    obtain ⟨hq, hd, _⟩ := Nat.mem_primeFactors.mp q.property
    obtain ⟨i, hi, di⟩ := h.places q.val hq hd
    exact ⟨⟨i, hi⟩, di⟩
  obtain ⟨s, ds⟩ := Classical.axiomOfChoice each
  have large := h.crossed
  refine ⟨s, ?_, eq_residue hg hm s (by omega) ds⟩
  let r : ↥(a*p).primeFactors :=
    ⟨p, Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_mul_left p a, hm.ne'⟩⟩
  by_contra! uniform
  have dv : (a*p)^g ∣ y + (s r).val := by
    refine dvd_of_moduli_dvd hm (by omega) ?_
    intro q
    have := ds q
    rw [show s q = s r from (not_ne_iff.mp (fun ne => uniform ⟨q, r, ne⟩))] at this
    exact this
  have := Nat.le_of_dvd (by omega : 0 < y + (s r).val) dv
  omega

end ErdosWoods.Comparison.Four
