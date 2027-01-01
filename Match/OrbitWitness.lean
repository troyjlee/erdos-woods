import Match.OrbitLayer

/-!
# Recovering the prime powers of a quotient exponent from the radical

A matching quotient has exponent at most three times the binary logarithm
of the centre in the range below. Therefore a prime divisor of the exponent
is too small to account for an entire layer. For every ℓ^a dividing that
exponent, each neighbour contains a prime one modulo ℓ^a.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1500

namespace ErdosWoods.Three

namespace PowerSpacing

private theorem log_cost {n : ℕ} (hn : 122≤n) : 2^79*(3*n)^5≤2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have grow : (3*(n+1))^5≤2*(3*n)^5 := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0<(8:ℕ)^5)
      calc
        _ = (8*(3*(n+1)))^5 := by ring
        _ ≤ (9*(3*n))^5 := Nat.pow_le_pow_left (by omega) _
        _ = 9^5*(3*n)^5 := by rw [mul_pow]
        _ ≤ 8^5*2*(3*n)^5 := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by ring
    calc
      _ ≤ 2^79*(2*(3*n)^5) := Nat.mul_le_mul_left _ grow
      _ = 2^79*(3*n)^5*2 := by ring
      _ ≤ 2^n*2 := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ _ _).symm

theorem exponent_cost {x y i w j : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (hi : i<3) (v : y+i=(x+i)*w^j) (high : 2^122≤x+1) :
    2^79*j^5≤x+1 := by
  let n := Nat.log 2 (x+1)
  have hn : 122≤n := Nat.le_log_of_pow_le (by decide) high
  have wp : 2≤w := by
    by_contra! low
    have u := Nat.mul_le_mul_left (x+i) (Nat.pow_le_pow_left (show w≤1 by omega) j)
    rw [←v,one_pow,mul_one] at u
    omega
  have t : 2^j*(x+1)≤4*(y+1) := by
    calc
      _ ≤ w^j*(2*(x+i)) := Nat.mul_le_mul (Nat.pow_le_pow_left wp j) (by omega)
      _ = 2*(y+i) := by rw [v];ring
      _ ≤ _ := by omega
  have small : 2^(j*5)<2^157*(x+1)^13 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=(x+1)^5)
    calc
      _ = (2^j*(x+1))^5 := by rw [mul_pow,pow_mul]
      _ ≤ (4*(y+1))^5 := Nat.pow_le_pow_left t _
      _ = 4^5*(y+1)^5 := by rw [mul_pow]
      _ < 4^5*(2^147*(x+1)^18) := Nat.mul_lt_mul_of_pos_left (match_power same) (by decide)
      _ = _ := by ring
  have upper : x+1<2^(n+1) := Nat.lt_pow_succ_log_self (by decide) _
  have le : j≤3*n := by
    have h := small.trans (Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left upper (by decide : 13≠0)) (by decide))
    rw [←pow_mul,←pow_add] at h
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp h
    omega
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)).trans
    ((log_cost hn).trans (Nat.pow_log_le_self 2 (by omega)))

end PowerSpacing

theorem match_orbit_witness {x y i k w j ℓ a : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hi : i<3) (hk : k<3) (adj : i+1=k ∨ k+1=i)
    (v : y+i=(x+i)*w^j) (high : 2^122≤x+1)
    (pr : ℓ.Prime) (ap : 0<a) (dv : ℓ^a∣j) :
    ∃ r : ℕ, r.Prime ∧ r∣x+k ∧ ℓ^a∣r-1 := by
  obtain ⟨D,d,b,_,f⟩ := match_orbit_layer lt same div hi hk adj v pr ap dv
  have jp : 0<j := Nat.pos_of_ne_zero (by intro e;rw [e,pow_zero,mul_one] at v;omega)
  have small := PowerSpacing.exponent_cost lt same hi v high
  have lj := Nat.le_of_dvd jp ((dvd_pow_self ℓ ap.ne').trans dv)
  have ne : D≠1 := by
    intro one
    rw [one,mul_one] at b
    exact b.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lj _)).trans small)
  obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd ne
  exact ⟨r,rp,rd.trans d,f r rp rd⟩

/-- The exponent divides the lcm of the prime predecessors, so no
extra prime powers coming from multiplicities in a neighbour are needed. -/
theorem match_orbit_lcm {x y i k w j : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hi : i<3) (hk : k<3) (adj : i+1=k ∨ k+1=i)
    (v : y+i=(x+i)*w^j) (high : 2^122≤x+1) :
    j ∣ (x+k).primeFactors.lcm (fun r => r-1) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro ℓ a pr dv
  by_cases zero : a=0
  · simp [zero]
  obtain ⟨r,rp,rd,c⟩ := match_orbit_witness lt same div hi hk adj v high pr (by omega) dv
  exact c.trans (Finset.dvd_lcm (f:=fun r : ℕ => r-1) (rp.mem_primeFactors rd (by omega)))

theorem match_orbit_gcd {x y w j : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^122≤x+1) (v : y+1=(x+1)*w^j) :
    j ∣ Nat.gcd (x.primeFactors.lcm (fun r => r-1))
      ((x+2).primeFactors.lcm (fun r => r-1)) :=
  Nat.dvd_gcd (match_orbit_lcm (k:=0) lt same div (by decide) (by decide) (by decide) v high)
    (match_orbit_lcm (k:=2) lt same div (by decide) (by decide) (by decide) v high)

#print axioms match_orbit_witness
#print axioms match_orbit_lcm
#print axioms match_orbit_gcd
end ErdosWoods.Three
