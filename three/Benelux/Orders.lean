import Benelux.ABC
import Three.BeneluxOrdersBound
import Three.BeneluxSizeWitness

/-!
# Finite searches for both odd-gcd tests

This uses the original Project 11 abc theorem only for the upper
bound on the second order. The lower search is elementary.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux
open Reduced Reduced.Orders Shared

/-- An explicit bound on the second order for a fixed first entry and target. -/
def cutoff (a T : ℕ) :=
  max (4*(T+1)).log2 (2^(2^(78+12*(2*rate a) : ℕ) : ℕ))

theorem upper_cutoff {a b n k T : ℕ} (ha : 0 < a) (lt : a < b)
    (same : (a+1).primeFactors = (b+1).primeFactors)
    (ne : (a+1)^(n+(k+1)) ≠ (b+1)^n) (small : (upper_form a b n k).natAbs ≤ T) :
    k ≤ cutoff a T := by
  by_contra! hgt
  let q := 2*rate a
  let s := 78+12*q
  have q2 : 2 ≤ q := by unfold q;have := rate_pos a;omega
  have beyond : 2^(2^s : ℕ) < k := (le_max_right _ _).trans_lt hgt
  have large : 4*(T+1) ≤ 2^k := Nat.lt_log2_self.le.trans
    (Nat.pow_le_pow_right (by decide) ((le_max_left _ _).trans_lt hgt))
  have bits : 2*((a+1).log2+2) ≤ k := by
    have r : (a+1).log2+1 ≤ rate a := Nat.le_mul_of_pos_right _ (by positivity)
    have u : s < 2^(2^s : ℕ) := Nat.lt_two_pow_self.trans Nat.lt_two_pow_self
    apply le_trans _ (u.trans beyond).le
    unfold s q
    omega
  obtain ⟨d,Z,W,dp,zp,eq,cop,big,defect⟩ :=
    upper_exception ha lt same ne small large bits
  have high : thresholdAt s ≤ W := by
    have t : 2*thresholdAt s ≤ 2^k := by
      unfold thresholdAt
      rw [←pow_succ']
      exact Nat.pow_le_pow_right (by decide) beyond
    exact (Nat.lt_of_mul_lt_mul_left (t.trans_lt big)).le
  exact defect.not_ge (abc_power q2 dp zp eq cop high)

#print axioms upper_cutoff

/-- For the odd-gcd target, even the exceptional case of equal powers
has a bounded witness. The two finite bounds depend only on the inputs. -/
theorem upper_size_iff {a b : ℕ} (ha : 1 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors) :
    let T := oddGcd a b ^ 2
    (∃ n k, 0 < n+k ∧ (upper_form a b n k).natAbs ≤ T) ↔
      ∃ n k, 0 < n+k ∧ k ≤ cutoff a T ∧
        n * (b-a) < (b+1) * (((T+1).log2+1) + (k+1)*((a+1).log2+1)) ∧
        (upper_form a b n k).natAbs ≤ T := by
  have ap : 0 < a := by omega
  constructor
  · rintro ⟨n,k,pos,hit⟩
    by_cases e : (a+1)^(n+(k+1)) = (b+1)^n
    · have first := (dependent_size ap lt left right (i:=1) (by decide)
        (Or.inl (by omega)) e).1
      exact ⟨1,0,by decide,Nat.zero_le _,upper_n lt first,first⟩
    exact ⟨n,k,pos,upper_cutoff ap lt right e hit,upper_n lt hit,hit⟩
  · rintro ⟨n,k,p,_,_,h⟩
    exact ⟨n,k,p,h⟩

#print axioms upper_size_iff

end ErdosWoods.Three.Benelux
