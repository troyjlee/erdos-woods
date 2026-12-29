import Three.BeneluxReducedMinors

/-!
# Multiplicity spread needed for either oriented exception

Every prime in the central column tests the other primes. An exception
requires the product of powers governed by their valuation minors to
be large for *each* such prime. Only unlike primitive parities require
squaring this product.
-/
set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reduced

/-- The least positive doubling factor making the primitive exponents
have like parity. -/
def phase (X Y p : ℕ) :=
  if slope Y X p % 2 = slope X Y p % 2 then (1:ℕ) else 2

theorem phase_pos (X Y p : ℕ) : 0 < phase X Y p := by unfold phase; split <;> omega

theorem phase_same (X Y p : ℕ) :
    phase X Y p * slope Y X p % 2 = phase X Y p * slope X Y p % 2 := by
  unfold phase
  split <;> omega

theorem volume_pow {X Y p k : ℕ} (hx : 0 < X) (hy : 0 < Y)
    (eq : X.primeFactors = Y.primeFactors) (hp : p ∈ X.primeFactors) (hk : 0 < k) :
    volume X Y p ^ k =
      low (X^(k*slope Y X p)) (Y^(k*slope X Y p)) *
      high (X^(k*slope Y X p)) (Y^(k*slope X Y p)) := by
  have m := slope_pos (Y:=X) (eq.subset hp)
  have n := slope_pos (Y:=Y) hp
  rw [volume_eq hx hy eq hp, width_product hx hy eq m n,
    width_product hx hy eq (Nat.mul_pos hk m) (Nat.mul_pos hk n), ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro q _
  rw [←pow_mul, mul_comm _ k]
  unfold spread
  rw [mul_add,Nat.mul_sub,Nat.mul_sub,←mul_assoc,←mul_assoc]

theorem width_lt_volume {X Y p : ℕ} (hx : 0 < X) (hy : 0 < Y)
    (eq : X.primeFactors = Y.primeFactors) (hp : p ∈ X.primeFactors) :
    width X Y (phase X Y p*slope Y X p) (phase X Y p*slope X Y p) <
      volume X Y p ^ phase X Y p := by
  rw [volume_pow hx hy eq hp (phase_pos X Y p)]
  have lt (U V : ℕ) (hu : 0 < U) (hv : 0 < V) : spread U V < U*V := by
    have := Nat.le_mul_of_pos_left V hu
    have := Nat.le_mul_of_pos_right U hv
    unfold spread
    omega
  apply lt _ _ (low_pos (by positivity))
  unfold high
  rw [Nat.gcd_comm]
  exact low_pos (by positivity)

theorem upper_minors {a b p : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors) (right : (a+1).primeFactors = (b+1).primeFactors)
    (bad : oddRad b < upper a b) (hp : p ∈ (a+1).primeFactors) :
    a.gcd b * oddRad b + 1 < volume (a+1) (b+1) p ^ phase (a+1) (b+1) p := by
  have hk := phase_pos (a+1) (b+1) p
  have hm := slope_pos (Y:=a+1) (right.subset hp)
  have h := (upper_exception ha lt left right bad
    (.inl (Nat.mul_pos hk hm).ne')).2.1 (phase_same _ _ _)
  exact Nat.lt_of_le_of_lt h (width_lt_volume (by omega) (by omega) right hp)

theorem lower_minors {a b p : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors) (right : (a+1).primeFactors = (b+1).primeFactors)
    (bad : oddRad (b+1) < lower a b) (hp : p ∈ a.primeFactors) :
    oddRad (b+1) * (a+1).gcd (b+1) + 1 < volume a b p ^ phase a b p := by
  have hk := phase_pos a b p
  have hm := slope_pos (Y:=a) (left.subset hp)
  have h := (lower_exception ha lt left right bad
    (.inl (Nat.mul_pos hk hm).ne')).2.2 (phase_same _ _ _)
  exact Nat.lt_of_le_of_lt h (width_lt_volume ha (ha.trans lt) left hp)

/-- A single small product of minors proves the upper inequality. -/
theorem upper_certificate {a b p : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors) (right : (a+1).primeFactors = (b+1).primeFactors)
    (hp : p ∈ (a+1).primeFactors)
    (small : volume (a+1) (b+1) p ^ phase (a+1) (b+1) p ≤ a.gcd b * oddRad b + 1) :
    (fresh a b).gcd (b+2) ≤ oddRad b :=
  le_of_not_gt fun h => (upper_minors ha lt left right h hp).not_ge small

/-- A single small product of minors proves the lower inequality. -/
theorem lower_certificate {a b p : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors) (right : (a+1).primeFactors = (b+1).primeFactors)
    (hp : p ∈ a.primeFactors)
    (small : volume a b p ^ phase a b p ≤ oddRad (b+1) * (a+1).gcd (b+1) + 1) :
    (fresh a b).gcd (b-1) ≤ oddRad (b+1) :=
  le_of_not_gt fun h => (lower_minors ha lt left right h hp).not_ge small

#print axioms upper_certificate
#print axioms lower_certificate
end ErdosWoods.Three.Benelux.Reduced
