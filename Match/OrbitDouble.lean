import Match.OrbitDivisors

/-!
# Recognizing the quotient from factors

The product of two proper divisors of the center quotient V can be
one up to sign modulo both endpoints (with the same sign) only if
it equals V or one. Consequently, when p^j properly divides V, the
only possible positive signed period k≤2j has p^k=V.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 2000
namespace ErdosWoods.Three
open private adjacent from Match.PowerOrder

theorem match_divisor_product {x y V a b : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^80≤x+1) (v : y+1=(x+1)*V)
    (da : a∣V) (db : b∣V) (ap : 1<a) (small : b<V)
    (sign : a*b ≡ 1 [MOD x.lcm (x+2)] ∨ x.lcm (x+2)∣a*b+1) : a*b=V := by
  have av : V ≡ 1 [MOD x] := adjacent lt (div 0 (by decide)) v (by decide)
  have bv : V ≡ 1 [MOD x+2] := adjacent lt (div 2 (by decide)) v (by decide)
  have pos : 1≤V := by omega
  have per : V ≡ 1 [MOD x.lcm (x+2)] := by
    exact ((Nat.modEq_iff_dvd' pos).mpr
      (Nat.lcm_dvd ((Nat.modEq_iff_dvd' pos).mp av.symm) ((Nat.modEq_iff_dvd' pos).mp bv.symm))).symm
  obtain ⟨c,ac⟩ := da
  have dc : c∣V := ⟨a,ac.trans (mul_comm _ _)⟩
  have cs : c<V := by
    have cp := Nat.pos_of_dvd_of_pos dc (by omega)
    have := Nat.mul_lt_mul_of_pos_right ap cp
    rw [one_mul,←ac] at this
    exact this
  rw [ac] at per
  have co := (Nat.coprime_of_mul_modEq_one c per).symm
  have sg : b ≡ c [MOD x.lcm (x+2)] ∨ x.lcm (x+2)∣b+c := by
    rcases sign with h|h
    · exact Or.inl (Nat.ModEq.cancel_left_of_coprime co (h.trans per.symm))
    right
    apply co.dvd_of_dvd_mul_left
    rw [mul_add]
    exact ((per.add_left (a*b)).dvd_iff dvd_rfl).mpr h
  rcases lt_trichotomy b c with h|h|h
  · exact False.elim ((not_or.mpr (match_divisor_spacing lt same div high v db dc h cs)) sg)
  · rw [h,←ac]
  exfalso
  obtain ⟨n,m⟩ := match_divisor_spacing lt same div high v dc db h small
  rcases sg with e|e
  · exact n e.symm
  exact m (by rwa [add_comm c b])

theorem match_short_power {x y V p j k : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^80≤x+1) (v : y+1=(x+1)*V)
    (pp : 1<p) (d : p^j∣V) (sm : p^j<V)
    (kp : 0<k) (short : k≤2*j)
    (sign : p^k ≡ 1 [MOD x.lcm (x+2)] ∨ x.lcm (x+2)∣p^k+1) : p^k=V := by
  let r := min j k
  have rp : 0<r := by unfold r;omega
  have rj : r≤j := min_le_left _ _
  have kj : k-r≤j := by unfold r;omega
  have e : p^k=p^r*p^(k-r) := by rw [←pow_add,Nat.add_sub_of_le (min_le_right j k)]
  rw [e] at sign ⊢
  exact match_divisor_product lt same div high v ((Nat.pow_dvd_pow p rj).trans d)
    ((Nat.pow_dvd_pow p kj).trans d) (Nat.one_lt_pow rp.ne' pp)
    ((Nat.pow_le_pow_right pp.pos kj).trans_lt sm) sign

theorem match_double_period {x y p j W k : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^80≤x+1)
    (v : y+1=(x+1)*(p^j*W)) (pp : 1<p) (jp : 0<j) (wp : 1<W)
    (co : p.Coprime W) (kp : 0<k)
    (sign : p^k ≡ 1 [MOD x.lcm (x+2)] ∨ x.lcm (x+2)∣p^k+1) :
    2*j < k := by
  by_contra! short
  have sm : p^j<p^j*W := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left wp (Nat.one_lt_pow jp.ne' pp).pos
  have e := match_short_power lt same div high v pp (dvd_mul_right _ _) sm kp short sign
  have d : W ∣ p^k := by rw [e];exact dvd_mul_left _ _
  exact wp.ne' ((co.symm.pow_right k).eq_one_of_dvd d)

#print axioms match_divisor_product
#print axioms match_short_power
#print axioms match_double_period
end ErdosWoods.Three
