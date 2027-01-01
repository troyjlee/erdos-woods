import Match.OrbitMixed

/-!
# Mixed quotient periods

For a quotient p^j W, both the period of p up to sign and the first
exponent representing an inverse of W up to sign can be constrained
at each adjacent modulus separately. In particular j is recoverable
from the triple start, the position, the base p and the cofactor W.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2000

namespace ErdosWoods.Three
open private adjacent from Match.PowerOrder

theorem match_mixed_first {x y i k p j W : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^80≤x+1)
    (hi : i<3) (hk : k<3) (adj : i+1=k ∨ k+1=i)
    (v : y+i=(x+i)*(p^j*W)) (pp : 1<p) (wp : 1<W) :
    p^j*W ≡ 1 [MOD x+k] ∧
    (∀ d : ℕ, d<j → ¬p^d*W ≡ 1 [MOD x+k] ∧ ¬x+k∣p^d*W+1) ∧
    (∀ d : ℕ, 0<d → d≤j → ¬p^d ≡ 1 [MOD x+k] ∧ ¬x+k∣p^d+1) := by
  have pos : 0<p := by omega
  refine ⟨adjacent lt (div k hk) v adj,?_,?_⟩
  · intro d dj
    have h : y+i=(x+i)*(p^d*W*p^(j-d)) := by
      rw [mul_right_comm (p^d) W,←pow_add,Nat.add_sub_of_le dj.le,v]
    exact match_proper_factor lt same div high hi hk adj h
      (wp.trans_le (Nat.le_mul_of_pos_left _ (by positivity))) (Nat.one_lt_pow (by omega) pp)
  intro d dp dj
  have h : y+i=(x+i)*(p^d*(p^(j-d)*W)) := by
    rw [←mul_assoc (p^d),←pow_add,Nat.add_sub_of_le dj,v]
  exact match_proper_factor lt same div high hi hk adj h
    (Nat.one_lt_pow dp.ne' pp) (wp.trans_le (Nat.le_mul_of_pos_left _ (by positivity)))

#print axioms match_mixed_first
end ErdosWoods.Three
