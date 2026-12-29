import Three.BeneluxAllowanceCases

/-!
# The common gap up to a factor of two

Remove from Y-X the gcd with X³-X. The quotient divides the common
gap and is either the full common gap or half of it. If the first
height estimate rules out the smaller value, the larger one is forced.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared
open Reduced

def residual (X Y : ℕ) := (Y-X)/Nat.gcd (Y-X) (X^3-X)

private theorem split_product {d a b : ℕ} (h : d ∣ a*b) :
    d ∣ d.gcd a * d.gcd b := Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr h

/-- No support assumption is needed for either divisibility. -/
theorem residual_dvd {x y : ℕ} (lt : x < y) :
    residual (x+1) (y+1) ∣ commonGap x y ∧
    commonGap x y ∣ overlap x y * residual (x+1) (y+1) := by
  let d := Nat.gcd (y-x) (x*(x+1)*(x+2))
  have step : residual (x+1) (y+1) = (y-x)/d := by
    unfold residual
    rw [Nat.add_sub_add_right,show (x+1)^3-(x+1)=x*(x+1)*(x+2) from
      Nat.sub_eq_of_eq_add (by ring)]
  have dv : d ∣ y-x := Nat.gcd_dvd_left _ _
  have p : d ∣ x*(x+1)*(x+2) := Nat.gcd_dvd_right _ _
  rw [step]
  constructor
  · apply Nat.dvd_gcd
    · apply Nat.div_dvd_div_left dv
      apply Nat.dvd_gcd
      · exact (dvd_mul_right _ _).trans (gap_dvd x y)
      exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) _
    · unfold gap
      rw [Nat.add_sub_add_right]
      apply Nat.div_dvd_div_left dv
      apply Nat.dvd_gcd
      · have h := (dvd_mul_right _ _).trans (gap_dvd (x+1) (y+1))
        rwa [Nat.add_sub_add_right] at h
      rw [mul_assoc]
      exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) _
  have column (i : ℕ) : d.gcd (x+i) ∣ (x+i).gcd (y+i) := by
    have h := Nat.gcd_dvd_gcd_of_dvd_left (x+i) dv
    rw [←show y+i-(x+i)=y-x by omega,Nat.gcd_sub_self_left (Nat.add_le_add_right lt.le i),
      Nat.gcd_comm (y+i)] at h
    exact h
  have left : d.gcd (x*(x+1)) ∣ x.gcd y * (x+1).gcd (y+1) := by
    have h := split_product (Nat.gcd_dvd_right d (x*(x+1)))
    have aux (i : ℕ) : (d.gcd (x*(x+1))).gcd (x+i) ∣ (x+i).gcd (y+i) :=
      (Nat.gcd_dvd_gcd_of_dvd_left _ (Nat.gcd_dvd_left _ _)).trans (column i)
    exact h.trans (Nat.mul_dvd_mul (aux 0) (aux 1))
  have total := (split_product p).trans (Nat.mul_dvd_mul left (column 2))
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_dvd_of_pos dv (Nat.sub_pos_of_lt lt))
  rw [mul_left_comm d, Nat.mul_div_cancel' dv]
  exact (Nat.mul_dvd_mul total (dvd_refl (commonGap x y))).trans
    (dvd_of_eq (determinant_identity x y))

#print axioms residual_dvd

theorem residual_cases {x y : ℕ} (lt : x < y) :
    commonGap x y = residual (x+1) (y+1) ∨
      commonGap x y = 2*residual (x+1) (y+1) := by
  obtain ⟨l,r⟩ := residual_dvd lt
  have h : overlap x y ∣ 2 := by
    have d : overlap x y ∣ x := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    have e : overlap x y ∣ x+2 := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
    simpa using Nat.dvd_sub e d
  have p := Nat.pos_of_dvd_of_pos l (Nat.gcd_pos_of_pos_left _ (gap_pos lt))
  obtain ⟨k,eq⟩ := l
  have step := r.trans (Nat.mul_dvd_mul h (dvd_refl _))
  rw [eq,mul_comm 2] at step
  rcases Nat.prime_two.eq_one_or_self_of_dvd k (Nat.dvd_of_mul_dvd_mul_left p step)
    with a|a
  · left;simpa [a] using eq
  right;rw [eq,a,mul_comm]

/-- The original height term combined with the two possible gap values. -/
def refined (X Y : ℕ) :=
  let A := allowance X Y
  let R := residual X Y
  if A ≤ R^2 then R^2 else max A (4*R^2)

theorem allowance_le_refined (X Y : ℕ) : allowance X Y ≤ refined X Y := by
  unfold refined
  dsimp
  split
  · assumption
  exact le_max_left _ _

theorem refined_bound {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) :
    refined (x+1) (y+1) ≤ commonGap x y ^ 2 ∧
    commonGap x y ^ 2 ≤ 4*refined (x+1) (y+1) := by
  have allow := allowance_bound hx lt same
  unfold refined
  dsimp
  rcases residual_cases lt with e|e
  · rw [e] at allow ⊢
    rw [ite_eq_left allow]
    omega
  rw [e,mul_pow] at allow ⊢
  split <;> omega

/-- Both refined tests use the same center in a matching triple. -/
theorem refined_obstruction {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) :
    coefficient y * (x.gcd y)^2 * refined (x+1) (y+1) < 17 * gap x y ^ 2 ∨
    coefficient (y+2) * ((x+2).gcd (y+2))^2 * refined (x+1) (y+1) <
      17 * gap (x+1) (y+1) ^ 2 :=
  size_obstruction hx lt same (refined_bound (by omega) lt same).1

theorem refine_test {a b : ℕ}
    (test : 17 * gap a b ^ 2 ≤
      min (coefficient b * (a.gcd b)^2 * allowance (a+1) (b+1))
        (coefficient (b+1) * ((a+1).gcd (b+1))^2 * allowance a b)) :
    17 * gap a b ^ 2 ≤
      min (coefficient b * (a.gcd b)^2 * refined (a+1) (b+1))
        (coefficient (b+1) * ((a+1).gcd (b+1))^2 * refined a b) :=
  test.trans (min_le_min (Nat.mul_le_mul_left _ (allowance_le_refined _ _))
    (Nat.mul_le_mul_left _ (allowance_le_refined _ _)))

#print axioms residual_cases
#print axioms refined_bound
#print axioms refined_obstruction
#print axioms refine_test
end ErdosWoods.Three.Benelux.Shared
