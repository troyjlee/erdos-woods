import Benelux.ABC
import Three.BeneluxGap
import Mathlib.Data.Set.Finite.Basic

/-!
# Finitely many possible violations of the Benelux prime bound

This proof uses the original Project 11 abc estimate with the determinant
equation, independently of the modified sources for the three-term bound.
-/

set_option autoImplicit false
set_option exponentiation.threshold 5000
namespace ErdosWoods.Three.Benelux

private theorem large_aux {n : ℕ} (hn : 4 ≤ n) : 2^4107 < thresholdAt n := by
  unfold thresholdAt
  have e : 4107 < 2^(2^n : ℕ) := lt_of_lt_of_le
    (by decide : 4107 < 2^(2^4 : ℕ)) (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) hn))
  exact Nat.pow_lt_pow_right (by decide) e

private theorem limit {T : ℕ} (size : 2^4107 < T)
    (abc : ∀ {x y z : ℕ}, 0 < x → 0 < y → x+y=z → x.Coprime y → T ≤ z →
      z^31 ≤ ((x*y*z).primeFactors.prod id)^37)
    {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (bad : min (oddRad b) (oddRad (b+1)) ≤
      (b-a) / (Nat.gcd a b * Nat.gcd (a+1) (b+1))) :
    b^31 < (2*T)^37 := by
  by_cases hb : 2^4107 < b
  · obtain ⟨x,y,z,hx,hy,eq,cop,high,small⟩ := witness ha lt hb left right bad
    have lo : z < T := lt_of_not_ge fun hz =>
      small.not_ge (abc hx hy eq cop hz)
    exact high.trans_lt (Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_left lo (by decide)) (by decide))
  · have h : b < T := (le_of_not_gt hb).trans_lt size
    have h' : b < 2*T := h.trans_le (Nat.le_mul_of_pos_left _ (by decide))
    exact (Nat.pow_lt_pow_left h' (by decide : 31 ≠ 0)).trans_le
      (Nat.pow_le_pow_right ((Nat.zero_le b).trans_lt h') (by decide))

/-- The entire reduced gap is strictly smaller than both odd radicals. -/
theorem reduced_gap_lt {n : ℕ} (hn : 152 ≤ n) {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (large : (2*2^(2^(2^n : ℕ) : ℕ))^37 ≤ b^31) :
    (b-a) / (Nat.gcd a b * Nat.gcd (a+1) (b+1)) < min (oddRad b) (oddRad (b+1)) :=
  lt_of_not_ge fun bad => (limit (T := thresholdAt n)
    (large_aux ((by decide : 4 ≤ 152).trans hn)) (abc_bound_strong hn)
    ha lt left right bad).not_ge large

/-- Every possible exception is confined to an explicit finite interval. -/
theorem exception_bound {n : ℕ} (hn : 152 ≤ n) {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (bad : min (oddRad b) (oddRad (b+1)) < fresh a b) :
    b^31 < (2*2^(2^(2^n : ℕ) : ℕ))^37 :=
  lt_of_not_ge fun large => bad.not_ge ((fresh_le_gap lt).trans
    (reduced_gap_lt hn ha lt left right large).le)

theorem above_cutoff {n : ℕ} (hn : 152 ≤ n) {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (large : (2*2^(2^(2^n : ℕ) : ℕ))^37 ≤ b^31) :
    fresh a b ≤ min (oddRad b) (oddRad (b+1)) :=
  le_of_not_gt fun bad => (exception_bound hn ha lt left right bad).not_ge large

private theorem finite_aux (B : ℕ) (S : Set (ℕ × ℕ))
    (h : ∀ a b, (a,b) ∈ S → a < b ∧ b^31 < B) : S.Finite := by
  refine ((Finset.range B ×ˢ Finset.range B).finite_toSet).subset ?_
  rintro ⟨a,b⟩ hm
  obtain ⟨lt,hi⟩ := h a b hm
  have hb : b < B := (Nat.le_self_pow (by decide : 31 ≠ 0) b).trans_lt hi
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (lt.trans hb), Finset.mem_range.mpr hb⟩

private theorem finite_at {n : ℕ} (hn : 152 ≤ n) :
    {u : ℕ × ℕ | 0 < u.1 ∧ u.1 < u.2 ∧
      u.1.primeFactors = u.2.primeFactors ∧
      (u.1+1).primeFactors = (u.2+1).primeFactors ∧
      min (oddRad u.2) (oddRad (u.2+1)) < fresh u.1 u.2}.Finite := by
  apply finite_aux ((2 * 2^(2^(2^n : ℕ) : ℕ))^37)
  rintro a b ⟨ha,lt,l,r,bad⟩
  exact ⟨lt,exception_bound hn ha lt l r bad⟩

theorem finite_exceptions :
    {u : ℕ × ℕ | 0 < u.1 ∧ u.1 < u.2 ∧
      u.1.primeFactors = u.2.primeFactors ∧
      (u.1+1).primeFactors = (u.2+1).primeFactors ∧
      min (oddRad u.2) (oddRad (u.2+1)) < fresh u.1 u.2}.Finite :=
  finite_at (n:=152) le_rfl

#print axioms reduced_gap_lt
#print axioms exception_bound
#print axioms above_cutoff
#print axioms finite_exceptions
end ErdosWoods.Three.Benelux
