import Match.OrbitWeighted

/-!
# Long signed periods of a mixed base

When p^j W is a quotient and p has signed period k at an adjacent
entry, division k=mj+r makes W^m a signed residue of the divisor p^r.
The residue bound applies also for r=0.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 2000

namespace ErdosWoods.Three
namespace PowerSpacing

theorem reduce_period {p j W k a : ℕ} (per : p^j*W ≡ 1 [MOD a])
    (sign : p^k ≡ 1 [MOD a] ∨ a∣p^k+1) :
    p^(k%j) ≡ W^(k/j) [MOD a] ∨ a∣p^(k%j)+W^(k/j) := by
  have work : p^k*W^(k/j) ≡ p^(k%j) [MOD a] := by
    have h := (per.pow (k/j)).mul_right (p^(k%j))
    rw [one_pow,one_mul,mul_pow,←pow_mul,mul_right_comm,←pow_add,Nat.div_add_mod] at h
    exact h
  rcases sign with pos|neg
  · exact Or.inl (by simpa only [one_mul] using work.symm.trans (pos.mul_right (W^(k/j))))
  right
  exact ((work.add_right (W^(k/j))).dvd_iff dvd_rfl).mp (by
    simpa only [add_mul,one_mul] using dvd_mul_of_dvd_left neg (W^(k/j)))

theorem split_period {p j W k : ℕ} (pp : 1<p) (jp : 0<j) (wp : 1<W)
    (co : p.Coprime W) (kp : 0<k) :
    p^j*W=p^(k%j)*(p^(j-k%j)*W) ∧ 1<p^(j-k%j)*W ∧
      p^(k%j)≠W^(k/j) ∧ (p^(k%j)).Coprime (W^(k/j)) := by
  have h := Nat.mod_lt k jp
  have hc := co.pow (k%j) (k/j)
  refine ⟨?_,wp.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))),?_,hc⟩
  · rw [←mul_assoc (p^(k%j)),←pow_add,Nat.add_sub_of_le h.le]
  intro e
  have ha := hc.eq_one_of_dvd (dvd_of_eq e)
  have hb := ha
  rw [e] at hb
  have r : k%j=0 := by
    by_contra ne
    have := Nat.one_lt_pow ne pp
    omega
  have d : k/j=0 := by
    by_contra ne
    have := Nat.one_lt_pow ne wp
    omega
  have := Nat.div_add_mod k j
  rw [r,d,mul_zero] at this
  omega

end PowerSpacing

open PowerSpacing
open private adjacent from Match.PowerOrder

theorem match_mixed_period {x y i l s p j W k : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (hi : i<3) (hl : l<3) (adj : i+1=l ∨ l+1=i)
    (v : y+i=(x+i)*(p^j*W)) (pp : 1<p) (jp : 0<j) (wp : 1<W)
    (co : p.Coprime W) (kp : 0<k) (sign : p^k ≡ 1 [MOD x+l] ∨ x+l∣p^k+1) :
    x+l < 5*s*(W^(k/j))^2 := by
  have h := reduce_period (adjacent lt (div l hl) v adj) sign
  obtain ⟨e,big,ne,cp⟩ := split_period pp jp wp co kp
  rw [e] at v
  exact match_factor_residue lt same div gap hi hl adj v
    (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)) big ne cp h

#print axioms match_mixed_period
end ErdosWoods.Three
