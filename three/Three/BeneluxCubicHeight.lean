import Three.BeneluxFourthRemainder

/-!
# A height estimate from the cubic discriminant

For a ≥ 300000 we prove three bounds on b. The first two improve
constants for moderate a. The third reduces the exponent to 23/15.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ErdosWoods.Three.Benelux.CubicCaps

private theorem scale {a b n t : ℕ} (ha : 300000 ≤ a) (wide : 5000*a ≤ b) (hn : 32 ≤ n)
    (h : n*(b*(b+1))^2 + 15*a^2*b^2 + a^6 =
      (18*a+9)*b^3 + (12*a+8)*b^2 + (6*a^5+15*a^4+20*a^3)*b)
    (ht : t*(b*(b+1)) + a^3 = (3*a^2+3*a+1)*b) :
    299*a^2*b^2 ≤ 100*t*b^3 ∧ 100*n*b^3 ≤ 601*a^5 := by
  have pa : 0 < a := by omega
  have pb : 0 < b := by omega
  constructor
  · have s : 299*a^2 ≤ 100*t*b := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos b)
      nlinarith only [ht,Nat.mul_le_mul_left (a^2) wide,
        Nat.mul_le_mul_left (a^2) ha,Nat.zero_le (a*b),pb,Nat.zero_le (a^2)]
    nlinarith only [Nat.mul_le_mul_right (b^2) s]
  · have low : 250*((18*a+9)*b^3 + (12*a+8)*b^2) ≤ b^4 := by
      nlinarith only [Nat.mul_le_mul_right (b^2) (show 12*a+8 ≤ b by omega),
        Nat.mul_le_mul_right (b^3) (show 250*(18*a+10) ≤ b by omega)]
    have lead : 1000*(6*a^5+15*a^4+20*a^3) ≤ 6001*a^5 := by
      nlinarith only [Nat.mul_le_mul_right (a^4) ha,
        Nat.mul_le_mul_right (a^3) ha,Nat.zero_le (a^3)]
    have lhs : n*b^4 ≤ n*(b*(b+1))^2 := by
      rw [show b^4 = (b*b)^2 by ring]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _)
    apply Nat.le_of_mul_le_mul_right _ pb
    nlinarith only [h,lhs,low,Nat.mul_le_mul_right b lead,
      Nat.mul_le_mul_right (b^4) hn,Nat.zero_le (a^2*b^2), Nat.zero_le (a^6),
      Nat.zero_le (a^5*b)]

private theorem shorter {a b n t : ℕ} (pa : 0 < a)
    (l : 299*a^2*b^2 ≤ 100*t*b^3) (r : 100*n*b^3 ≤ 601*a^5)
    (h : t ≤ 44*n ∨ 2*t^2 ≤ n^3) :
    b^2 < 89*a^3 ∨ b^7 < 13*a^11 := by
  rcases h with h | h
  · left
    apply Nat.lt_of_mul_lt_mul_left (a:=a^2)
    nlinarith only [l,r,Nat.mul_le_mul_right (b^3) h,Nat.pow_pos pa (n:=5)]
  · right
    have p := Nat.mul_le_mul_right (b^3) (Nat.pow_le_pow_left l 2)
    have q := Nat.mul_le_mul_right (b^9) h
    have s := Nat.pow_le_pow_left r 3
    apply Nat.lt_of_mul_lt_mul_left (a:=a^4)
    nlinarith only [p,q,s,Nat.pow_pos pa (n:=15)]

private theorem longer {a b n t : ℕ} (pa : 0 < a)
    (l : 299*a^2*b^2 ≤ 100*t*b^3) (r : 100*n*b^3 ≤ 601*a^5)
    (h : t ≤ 6400*n ∨ t^4 < n^5) :
    b^2 < 12900*a^3 ∨ b^11 < 100*a^17 := by
  rcases h with h | h
  · left
    apply Nat.lt_of_mul_lt_mul_left (a:=a^2)
    nlinarith only [l,r,Nat.mul_le_mul_right (b^3) h,Nat.pow_pos pa (n:=5)]
  · right
    have p := Nat.mul_le_mul_right (b^3) (Nat.pow_le_pow_left l 4)
    have q := Nat.mul_le_mul_right (b^15) h.le
    have s := Nat.pow_le_pow_left r 5
    apply Nat.lt_of_mul_lt_mul_left (a:=a^8)
    nlinarith only [p,q,s,Nat.pow_pos pa (n:=25)]

/-- A cubic pair with a prime valuation decreasing in each position
satisfies both estimates. The upper exponent on a is now 17/11. -/
theorem height {a b : ℕ} (ha : 300000 ≤ a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (miss : ¬a ∣ b) (miss' : ¬a+1 ∣ b+1)
    (cap : b ∣ a^3) (cap' : b+1 ∣ (a+1)^3) :
    (b^2 < 89*a^3 ∨ b^7 < 13*a^11) ∧
    (b^2 < 12900*a^3 ∨ b^11 < 100*a^17) := by
  have pa : 0 < a := by omega
  by_cases wide : 5000*a ≤ b
  · obtain ⟨n,hn,h⟩ := thirty_two pa lt left right miss miss' cap cap'
    obtain ⟨t,ht,k,hk,eq⟩ := discriminant pa lt cap cap' h
    obtain ⟨l,r⟩ := scale ha wide hn h ht
    have H : 32 ≤ (n:ℤ) := by exact_mod_cast hn
    exact ⟨shorter pa l r (by exact_mod_cast short_gap H hk eq),
      longer pa l r (by exact_mod_cast square_gap H hk eq)⟩
  · have low : b^2 < 89*a^3 := by
      nlinarith only [Nat.pow_lt_pow_left (lt_of_not_ge wide) (show 2 ≠ 0 by decide),
        Nat.mul_le_mul_right (a^2) ha,Nat.zero_le (a^2)]
    exact ⟨Or.inl low,Or.inl (by omega)⟩

/-- The fourth remainder lowers the asymptotic exponent to 23/15. -/
theorem finer_height {a b : ℕ} (ha : 300000 ≤ a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (miss : ¬a ∣ b) (miss' : ¬a+1 ∣ b+1)
    (cap : b ∣ a^3) (cap' : b+1 ∣ (a+1)^3) :
    b^2 < 4030000*a^3 ∨ b^15 < 25*a^23 := by
  have pa : 0 < a := by omega
  by_cases wide : 5000*a ≤ b
  · obtain ⟨n,hn,h⟩ := thirty_two pa lt left right miss miss' cap cap'
    obtain ⟨t,ht,k,hk,eq⟩ := discriminant pa lt cap cap' h
    obtain ⟨l,r⟩ := scale ha wide hn h ht
    have u : t ≤ 2000000*n ∨ 16*t^6 ≤ n^7 := by
      exact_mod_cast fourth_gap (by exact_mod_cast hn) hk eq
    rcases u with u|u
    · left
      apply Nat.lt_of_mul_lt_mul_left (a:=a^2)
      nlinarith only [l,r,Nat.mul_le_mul_right (b^3) u,Nat.pow_pos pa (n:=5)]
    · right
      have p := Nat.mul_le_mul_right (b^3) (Nat.pow_le_pow_left l 6)
      have q := Nat.mul_le_mul_right (b^21) u
      have s := Nat.pow_le_pow_left r 7
      apply Nat.lt_of_mul_lt_mul_left (a:=a^12)
      nlinarith only [p,q,s,Nat.pow_pos pa (n:=35)]
  · left
    nlinarith only [Nat.pow_lt_pow_left (lt_of_not_ge wide) (show 2 ≠ 0 by decide),
      Nat.mul_le_mul_right (a^2) ha,Nat.zero_le (a^2)]

#print axioms height
#print axioms finer_height
end ErdosWoods.Three.Benelux.CubicCaps
