module

public import Grid.Comparison.FourPowers

/-!
# Choosing a prefix of the descending prime list

We characterize a prefix of the descending factor list of `F` as a divisor
that contains every larger prime with its full multiplicity. Removing its
least prime preserves this condition. Taking the least prefix whose power
exceeds the block gives the search parameters and justifies the prime filter.
-/

@[expose] public section

namespace ErdosWoods.Comparison.Four

/-- Multiplicity form of the descending-prefix condition. -/
def Descending (F m : ℕ) : Prop :=
  m ∣ F ∧ ∀ r q : ℕ, r.Prime → r ∣ m → q.Prime → r < q →
    F.factorization q ≤ m.factorization q

theorem Descending.drop {F m a : ℕ} (h : Descending F m) (ha : 0 < a)
    (hm : m ≠ 1) (eq : m = a * m.minFac) : Descending F a := by
  have dv : a ∣ m := ⟨m.minFac, eq⟩
  refine ⟨dv.trans h.1, ?_⟩
  intro r q hr dr hq lt
  have ne : q ≠ m.minFac :=
    ((Nat.minFac_le_of_dvd hr.two_le (dr.trans dv)).trans_lt lt).ne'
  have bound := h.2 _ _ hr (dr.trans dv) hq lt
  have hp := Nat.minFac_prime hm
  have ee : m.factorization q = a.factorization q := by
    conv => lhs; arg 1; rw [eq]
    rw [Nat.factorization_mul ha.ne' hp.ne_zero, Finsupp.add_apply,
      hp.factorization, Finsupp.single_eq_of_ne ne, add_zero]
  exact bound.trans_eq ee

theorem roots_subpower {g y m q : ℕ} (hg : 3 ≤ g) (hy : 0 < y)
    (dv : m ∣ roots g y) (hq : q.Prime) (dq : q ∣ m) :
    ∃ i < 4, q ^ (g * m.factorization q) ∣ y + i := by
  obtain ⟨i, hi, full⟩ := roots_site hq hg hy (dq.trans dv)
  have pos : 0 < roots g y := powers_pos _ _
  have le := (Nat.factorization_prime_le_iff_dvd
    (Nat.pos_of_dvd_of_pos dv pos).ne' pos.ne').mpr dv q hq
  exact ⟨i, hi, (Nat.pow_dvd_pow q (Nat.mul_le_mul_left _ le)).trans full⟩

/-- Mathematical prefix data, including the certificate for the last
prime filter in the search. -/
structure Prefix (g y a p : ℕ) : Prop where
  lower : 2 ≤ a
  prime : p.Prime
  least : p ≤ a.minFac
  previous : a ^ g ≤ y + 3
  crossed : y + 3 < (a * p) ^ g
  places : ∀ q : ℕ, q.Prime → q ∣ a * p → ∃ i < 4, q ^ (g * (a*p).factorization q) ∣ y + i
  filter : ∀ q : ℕ, q.Prime → p < q → ∀ i < 4, q ^ g ∣ y + i → q ∣ a

theorem exists_prefix {g y : ℕ} (hg : 3 ≤ g) (hy : 7 ≤ y) (hd : y < D (g - 1) y) :
    ∃ a p : ℕ, Prefix g y a p := by
  classical
  let F := roots g y
  let eligible (m : ℕ) := Descending F m ∧ y + 3 < m ^ g
  have full : ∃ m, eligible m :=
    ⟨F, ⟨dvd_rfl, fun _ _ _ _ _ _ => le_rfl⟩, roots_pow_gt hy hg hd⟩
  let m := Nat.find full
  obtain ⟨desc, crossed⟩ := show eligible m from Nat.find_spec full
  have pos : 0 < m := Nat.pos_of_dvd_of_pos desc.1 (powers_pos _ _)
  have ne : m ≠ 1 := by
    intro eq
    rw [eq, one_pow] at crossed
    omega
  have prime := Nat.minFac_prime ne
  have dvd := Nat.minFac_dvd m
  obtain ⟨a, he⟩ := dvd
  have eq : m = a * m.minFac := he.trans (Nat.mul_comm _ _)
  have ha : 0 < a := Nat.pos_of_dvd_of_pos ⟨m.minFac, eq⟩ pos
  have smaller : a < m := by
    calc
      _ = a * 1 := (mul_one a).symm
      _ < a * m.minFac := Nat.mul_lt_mul_of_pos_left prime.one_lt ha
      _ = _ := eq.symm
  have previous : a ^ g ≤ y + 3 := le_of_not_gt fun ht =>
    smaller.not_ge (Nat.find_min' full (m := a) ⟨desc.drop ha ne eq, ht⟩)
  have lower : 2 ≤ a := by
    by_contra! h
    have h1 : a = 1 := by omega
    have same : m = m.minFac := by simpa only [h1, one_mul] using eq
    obtain ⟨i, hi, site⟩ := roots_subpower hg (by omega) desc.1 prime (Nat.minFac_dvd m)
    have one : m.factorization m.minFac = 1 := by
      exact (congrArg (fun k : ℕ => k.factorization m.minFac) same).trans prime.factorization_self
    rw [one, mul_one] at site
    have le := Nat.le_of_dvd (by omega : 0 < y + i) site
    have := Nat.pow_le_pow_left same.le g
    omega
  have least : m.minFac ≤ a.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : a ≠ 1)).two_le
      ((Nat.minFac_dvd a).trans ⟨m.minFac, eq⟩)
  refine ⟨a, m.minFac, lower, prime, least, previous, ?_, ?_, ?_⟩
  · rwa [← eq]
  · rw [← eq]
    exact fun _ hq dq => roots_subpower hg (by omega) desc.1 hq dq
  · intro q hq gt i hi di
    have d := high_dvd_roots hq hg (by omega) hi di
    have hqF := hq.factorization_pos_of_dvd (show 0 < F from powers_pos _ _).ne' d
    have le := desc.2 _ _ prime (Nat.minFac_dvd m) hq gt
    have qm := Nat.dvd_of_factorization_pos (hqF.trans_le le).ne'
    rw [eq, hq.dvd_mul] at qm
    exact qm.resolve_right (fun e => gt.ne' ((Nat.prime_dvd_prime_iff_eq hq prime).mp e))

end ErdosWoods.Comparison.Four
