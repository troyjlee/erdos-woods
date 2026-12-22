import SelectedArchivePrior

/-! # Prefix base supported on precisely the small primes -/
set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Archive
open OAI.NumberTheory.Transcendence.Arith Real Finset Selected
variable (K : Type) [Field K] [NumberField K] {S : Finset ℕ}

def modulusBase (S : Finset ℕ) := ∏ p ∈ S, p

theorem modulus_dvd {p : ℕ} (hp : p ∈ S) : p ∣ modulusBase S :=
  dvd_prod_of_mem (fun q : ℕ => q) hp

theorem modulus_positive (pr : ∀ p ∈ S, Nat.Prime p) : 0 < modulusBase S :=
  Finset.prod_pos fun p hp => (pr p hp).pos

theorem modulus_gt (pr : ∀ p ∈ S, Nat.Prime p) (hs : S.Nonempty) : 1 < modulusBase S := by
  obtain ⟨p,hp⟩ := hs
  exact (pr p hp).one_lt.trans_le (Nat.le_of_dvd (modulus_positive pr) (modulus_dvd hp))

theorem modulus_subset (pr : ∀ p ∈ S, Nat.Prime p) : (modulusBase S).primeFactors ⊆ S := by
  intro p hp
  obtain ⟨h,hp,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨q,hq,d⟩ := (h.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hp
  exact (Nat.prime_dvd_prime_iff_eq h (pr q hq)).mp d ▸ hq

theorem prefix_sum (pr : ∀ p ∈ S, Nat.Prime p) {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (sub : ℓ.primeFactors ⊆ S) :
    (∑ v ∈ points K S, v.place.weight * (-log (v.abv (ℓ:K)))) = log ℓ := by
  simp_rw [Selected.nat_log _ hℓ]
  rw [Selected.weight_sum K pr (fun p => (ℓ.factorization p:ℝ)*log p)]
  have eq : ℓ = ∏ p ∈ S, p ^ ℓ.factorization p := by
    refine (Nat.prod_primeFactors_pow_factorization hℓ).trans ?_
    apply prod_subset sub
    intro p _ hn
    rw [show ℓ.factorization p = 0 from Finsupp.notMem_support_iff.mp hn,pow_zero]
  conv_rhs => rw [eq,Nat.cast_prod]
  simp only [Nat.cast_pow]
  have hne (i : ℕ) (hi : i ∈ S) : (i:ℝ)^ℓ.factorization i ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (pr i hi).ne_zero)
  rw [log_prod hne]
  simp only [log_pow]

theorem positions_subset (pr : ∀ p ∈ S, Nat.Prime p) {G : ℕ} (i : Fin (G^40)) :
    (Tuning.positions (modulusBase S) G i).primeFactors ⊆ S := by
  rw [Tuning.positions,Tuning.modulus,Nat.primeFactors_pow _ (Nat.succ_ne_zero _)]
  exact modulus_subset pr

#print axioms prefix_sum
#print axioms positions_subset
end ErdosWoods.Comparison.Orders.Tree.Archive
