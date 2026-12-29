import Three.BeneluxOverlapSplit
import Three.BeneluxOverlapSingle

/-!
# Multiplicity changes detected by the common gap

A twice-square column forces every divisor of the common reduced
determinant to be one or minus one modulo eight. A failure therefore
gives two odd primes changing parity at different positions.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Overlap
open Shared

theorem split_divisors {x y i b : ℕ} (hx : 0 < x) (lt : x < y)
    (hi : i < 3) (eq : b^2*2=(x+i)*(y+i)) {m : ℕ} (hm : m ∣ commonGap x y) :
    m%8=1 ∨ m%8=7 := by
  obtain ⟨co,a,sq⟩ := common_split hx lt hi eq Nat.prime_two.prime.squarefree
  refine odd_residue (Nat.odd_iff.mp (Nat.coprime_two_left.mp (co.of_dvd_right hm))) ?_
  intro q hq big hit
  have : Fact q.Prime := ⟨hq⟩
  apply (ZMod.exists_sq_eq_two_iff (show q ≠ 2 by omega)).mp
  have z := (ZMod.natCast_eq_natCast_iff _ _ q).mpr (sq.of_dvd (hit.trans hm))
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_two] at z
  exact ⟨_,z.symm⟩

theorem common_changes {x y m : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ k < 3, (x+k).primeFactors = (y+k).primeFactors)
    (hm : m ∣ commonGap x y) (bad : m%8 ≠ 1 ∧ m%8 ≠ 7) :
    ∃ i < 3, ∃ j < 3, i ≠ j ∧ ∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧
    (x+i).factorization p % 2 ≠ (y+i).factorization p % 2 ∧
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ p ≠ q ∧
    (x+j).factorization q % 2 ≠ (y+j).factorization q % 2 := by
  apply two_changes hx lt same
  intro i hi b eq
  exact (split_divisors hx lt hi eq hm).elim bad.1 bad.2

theorem single_common {x y p : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ k < 3, (x+k).primeFactors = (y+k).primeFactors)
    (one : Only x y p) :
    (∀ m : ℕ, m ∣ commonGap x y → m%8=1 ∨ m%8=7) ∧ p.Coprime (commonGap x y) ∧
      ∃ t : ℕ, t^2 ≡ p [MOD commonGap x y] := by
  obtain ⟨hp,i,j,k,a,b,c,hi,hj,hk,ij,ik,jk,ea,eb,ec,alt⟩ := single hx lt same one
  exact ⟨fun _ h => split_divisors hx lt hj eb h,common_split hx lt hk ec hp.prime.squarefree⟩

#print axioms common_changes
#print axioms single_common
end ErdosWoods.Three.Benelux.Overlap
