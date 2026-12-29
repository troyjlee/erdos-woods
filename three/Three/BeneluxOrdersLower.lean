import Three.BeneluxOrdersCompare
import Three.BeneluxSizeWitness

/-! A bounded version of the original lower size test for every matching pair. -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reduced.Orders
open Shared

theorem lower_size_iff {a b : ℕ} (ha : 1 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors) :
    let T := oddGcd (a+1) (b+1)^2
    (∃ n k, 0 < n+k ∧ (lower_form a b n k).natAbs ≤ T) ↔
      ∃ n k, 0 < n+k ∧ k ≤ (T+1).log2 ∧ n ≤ max 1 k ∧
        (lower_form a b n k).natAbs ≤ T := by
  constructor
  · intro hit
    by_cases big : 4 ≤ a
    · rcases (lower_search big lt _).mp hit with first | ⟨n,k,kp,cap,nk,_,s⟩
      · exact ⟨1,0,by decide,Nat.zero_le _,le_max_left _ _,first⟩
      exact ⟨n,k,by omega,(Nat.le_log2 (by omega)).mpr cap,nk.trans (le_max_right _ _),s⟩
    have ap : a.Prime := by interval_cases a <;> decide
    have eq : b = a ^ b.primeFactorsList.length :=
      Nat.eq_prime_pow_of_unique_prime_dvd (by omega) fun h d =>
        (Nat.prime_dvd_prime_iff_eq h ap).mp (Nat.dvd_of_mem_primeFactors
          (left.symm.subset (Nat.mem_primeFactors.mpr ⟨h,d,by omega⟩)))
    have f := (dependent_size (by omega) lt left right (i:=0) (m:=b.primeFactorsList.length)
      (n:=1) (by decide) (Or.inr (by decide)) (by simpa using eq.symm)).2
    exact ⟨1,0,by decide,Nat.zero_le _,le_max_left _ _,f⟩
  · rintro ⟨n,k,p,_,_,h⟩
    exact ⟨n,k,p,h⟩

#print axioms lower_size_iff
end ErdosWoods.Three.Benelux.Reduced.Orders
