import Three.BeneluxReverseDifference
import Three.BeneluxReverseCost

/-!
# Two forward cubes force a loss at the third position

The first-difference bound on G, the third gcd, implies y² < 32x³
if G² ≥ 2x. In this range each of the two forward gcds has cube
at least 4y. Taking sixth powers of the three-gcd bound then gives
the opposite inequality. This argument only uses the two forward
support matches. With a third match, a reverse square is impossible.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reverse

theorem height {x y G : ℕ} (large : 512 ≤ x)
    (cost : 2*x ≤ G^2) (diff : y*G ≤ 6*(x+2)^2 + 6*y) :
    y^2 < 32*x^3 := by
  have lo : 30 ≤ G := by
    by_contra! bad
    have := Nat.pow_le_pow_left (show G ≤ 29 by omega) 2
    omega
  have row : 4*y*G ≤ 31*x^2 := by
    have grow := Nat.mul_le_mul_left y lo
    nlinarith only [large,diff,grow,Nat.mul_le_mul_left x large]
  have xpos : 0 < x := by omega
  apply Nat.lt_of_mul_lt_mul_left (a := 32*x)
  nlinarith only [Nat.pow_le_pow_left row 2,Nat.mul_le_mul_left (y^2) cost,
    Nat.pow_pos xpos (n:=4)]

private theorem allowance {x y : ℕ} (large : 512 ≤ x) (upper : y^2 < 32*x^3) :
    4*y ≤ x^3 := by
  have h := Nat.pow_le_pow_left large 3
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  nlinarith only [upper, Nat.mul_le_mul_left (x^3) h,Nat.zero_le (x^3)]

private theorem losses {x y G H J : ℕ} (cost : 2*x ≤ G^2)
    (one : 4*y ≤ H^3) (two : 4*y ≤ J^3) (prod : G*H*J < 2*y) :
    32*x^3 < y^2 := by
  have a := Nat.pow_le_pow_left cost 3
  have b := Nat.pow_le_pow_left one 2
  have c := Nat.pow_le_pow_left two 2
  apply Nat.lt_of_mul_lt_mul_right (a := 64*y^4)
  nlinarith only [Nat.mul_le_mul (Nat.mul_le_mul a b) c,Nat.pow_lt_pow_left prod (by decide : 6 ≠ 0)]

private theorem combine {x y G H J : ℕ} (large : 512 ≤ x)
    (diff : y * G ≤ 6*(x+2)^2 + 6*y) (prod : G*H*J < 2*y)
    (one : 4*y ≤ x^3 → 4*y ≤ H^3)
    (two : 4*y ≤ x^3 → 4*y ≤ J^3) :
    G^2 < 2*x := by
  by_contra! cost
  have hi := height large cost diff
  have al := allowance large hi
  exact hi.not_ge (losses cost (one al) (two al) prod).le

/-- At any two forward cubes, the remaining gcd is smaller than √(2x). -/
theorem third_gcd {x y : ℕ} (large : 512 ≤ x) (lt : x < y)
    (s₀ : x.primeFactors = y.primeFactors)
    (s₁ : (x+1).primeFactors = (y+1).primeFactors)
    (s₂ : (x+2).primeFactors = (y+2).primeFactors) :
    (y+1 ∣ (x+1)^3 → y+2 ∣ (x+2)^3 → (x.gcd y)^2 < 2*x) ∧
    (y ∣ x^3 → y+2 ∣ (x+2)^3 → ((x+1).gcd (y+1))^2 < 2*x) ∧
    (y ∣ x^3 → y+1 ∣ (x+1)^3 → ((x+2).gcd (y+2))^2 < 2*x) := by
  have hx : 0 < x := by omega
  have prod := product hx lt
  have first := cube hx lt s₀ (y:=y) (lo:=le_rfl)
  have second (cap : y+1 ∣ (x+1)^3) (h : 4*y ≤ x^3) :=
    cube (by omega) (by omega) s₁ cap (Nat.le_succ y)
      (h.trans (Nat.pow_le_pow_left (Nat.le_succ x) 3))
  have third (cap : y+2 ∣ (x+2)^3) (h : 4*y ≤ x^3) :=
    cube (by omega) (by omega) s₂ cap (Nat.le_add_right y 2)
      (h.trans (Nat.pow_le_pow_left (Nat.le_add_right x 2) 3))
  refine ⟨fun a b => combine large (left hx lt a b) prod (second a) (third b), ?_, ?_⟩
  · intro a b
    rw [mul_comm (x.gcd y)] at prod
    exact combine large (middle hx lt a b) prod (first a) (third b)
  · intro a b
    rw [mul_comm _ ((x+2).gcd (y+2)),← mul_assoc] at prod
    exact combine large (right hx lt a b) prod (first a) (second b)

/-- No choice of two forward cubes and a reverse square on the other
position can occur for a matching triple starting at or above 512. -/
theorem cubes_large {x y : ℕ} (large : 512 ≤ x) (lt : x < y)
    (s₀ : x.primeFactors = y.primeFactors)
    (s₁ : (x+1).primeFactors = (y+1).primeFactors)
    (s₂ : (x+2).primeFactors = (y+2).primeFactors) :
    (y+1 ∣ (x+1)^3 → y+2 ∣ (x+2)^3 → ¬ x ∣ y^2) ∧
    (y ∣ x^3 → y+2 ∣ (x+2)^3 → ¬ x+1 ∣ (y+1)^2) ∧
    (y ∣ x^3 → y+1 ∣ (x+1)^3 → ¬ x+2 ∣ (y+2)^2) := by
  obtain ⟨l,m,r⟩ := third_gcd large lt s₀ s₁ s₂
  exact ⟨fun a b c => (l a b).not_ge (reverse_square (by omega) lt s₀ c),
    fun a b c => (m a b).not_ge (le_trans (by omega) (reverse_square (by omega) (by omega) s₁ c)),
    fun a b c => (r a b).not_ge (le_trans (by omega) (reverse_square (by omega) (by omega) s₂ c))⟩

#print axioms third_gcd
#print axioms cubes_large
end ErdosWoods.Three.Benelux.Reverse
