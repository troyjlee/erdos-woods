import Three.BeneluxMiddleExact

/-!
# The product of the first tests controls the full endpoint gcds

At the adjacent pairs of a putative matching triple the first two
values cannot both be small. Even when the endpoint gcds share a
factor of two, their unused factors and the middle column compensate
for the overlap.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared
open Reduced

def overlap (x y : ℕ) := (x.gcd y).gcd ((x+2).gcd (y+2))

theorem overlaps {x y : ℕ} (hx : 0 < x) :
    gap x y * overlap x y = (x+2).gcd (y+2) * commonGap x y ∧
    gap (x+1) (y+1) * overlap x y = x.gcd y * commonGap x y := by
  have d := determinant_identity x y
  have a := Nat.gcd_pos_of_pos_left y hx
  have b := Nat.gcd_pos_of_pos_left (y+1) (by omega : 0 < x+1)
  have c := Nat.gcd_pos_of_pos_left (y+2) (by omega : 0 < x+2)
  unfold overlap
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos a b)
    rw [←mul_assoc,gap_mul,←mul_assoc,d,mul_comm]
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos b c)
  rw [←mul_assoc,gap_mul,Nat.add_sub_add_right,←mul_assoc,
    mul_comm ((x+1).gcd (y+1) * (x+2).gcd (y+2)),←mul_assoc,d,mul_comm]

theorem first_product {x y : ℕ} (hx : 0 < x) (lt : x < y) :
    first x y * first (x+1) (y+1) * overlap x y ^ 4 =
      (x.gcd y * (x+2).gcd (y+2))^2 *
      (commonGap x y ^ 4 * unused (x+1) (y+1)^2 *
        (unused x y * unused (x+2) (y+2))) := by
  have ⟨l,r⟩ := overlaps (y:=y) hx
  rw [first_exact hx lt,first_exact (by omega) (by omega)]
  calc
    _ = (gap x y * overlap x y)^2 * (gap (x+1) (y+1) * overlap x y)^2 *
        (unused (x+1) (y+1)^2 * (unused x y * unused (x+2) (y+2))) := by
      simp only [show 4 = 2+2 by decide,pow_add,pow_two]
      ac_rfl
    _ = _ := by
      rw [l,r]
      simp only [show 4 = 2+2 by decide,pow_add,pow_two]
      ac_rfl

private theorem two_endpoints {x y : ℕ} (hx : 0 < x)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (h : overlap x y = 2) : 2 ≤ unused x y * unused (x+2) (y+2) := by
  have p := unused_pos (b:=y) hx
  have q := unused_pos (a:=x+2) (b:=y+2) (by omega)
  by_contra! small
  have small₀ := Nat.le_mul_of_pos_right (unused x y) q
  have small₂ := Nat.le_mul_of_pos_left (unused (x+2) (y+2)) p
  have d := (unused_one (a:=x) (b:=y) hx (same 0 (by decide)) (by omega)).2
  have e := (unused_one (by omega) (same 2 (by decide)) (by omega)).2
  have two : 2 ∣ x := h ▸ ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _) :
    overlap x y ∣ x)
  have f : 4 ∣ y := (pow_dvd_pow_of_dvd two 2).trans d
  have g : 4 ∣ y+2 := (pow_dvd_pow_of_dvd (by omega : 2 ∣ x+2) 2).trans e
  omega

private theorem weight {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) :
    9 * overlap x y ^ 4 ≤ 8 * (commonGap x y ^ 4 * unused (x+1) (y+1)^2 *
      (unused x y * unused (x+2) (y+2))) := by
  have dp : overlap x y ∣ 2 := by
    have a : overlap x y ∣ x := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    have b : overlap x y ∣ x+2 := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
    simpa using Nat.dvd_sub b a
  have cp : 0 < commonGap x y := Nat.gcd_pos_of_pos_left _ (gap_pos lt)
  have mp : 0 < unused (x+1) (y+1) := unused_pos (by omega)
  have ep : 0 < unused x y * unused (x+2) (y+2) := Nat.mul_pos (unused_pos hx) (unused_pos (by omega))
  have c : commonGap x y ≠ 1 → 16 ≤ commonGap x y ^ 4 * unused (x+1) (y+1)^2 :=
    fun h => (Nat.pow_le_pow_left (show 2 ≤ commonGap x y by omega) 4).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  rcases Nat.prime_two.eq_one_or_self_of_dvd _ dp with h|h
  · have lb : 4 ≤ commonGap x y ^ 4 * unused (x+1) (y+1)^2 := by
      by_cases t : commonGap x y = 1
      · rw [t,one_pow,one_mul]
        exact Nat.pow_le_pow_left (exact_middle hx lt same t) 2
      exact le_trans (by decide) (c t)
    rw [h]
    exact le_trans (by decide : 9*1^4 ≤ 8*(4*1)) (Nat.mul_le_mul_left _ (Nat.mul_le_mul lb ep))
  have two : 2 ∣ x := h ▸ ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _) :
    overlap x y ∣ x)
  have odd : ¬2 ∣ unused (x+1) (y+1) :=
    fun d => by have := d.trans ((unused_dvd _ _).trans (Nat.gcd_dvd_left _ _)); omega
  have lb : 9 ≤ commonGap x y ^ 4 * unused (x+1) (y+1)^2 := by
    by_cases t : commonGap x y = 1
    · have := exact_middle hx lt same t
      rw [t,one_pow,one_mul]
      exact Nat.pow_le_pow_left (by omega : 3 ≤ unused (x+1) (y+1)) 2
    exact le_trans (by decide) (c t)
  have ends := two_endpoints hx same h
  rw [h]
  exact le_trans (by decide : 9*2^4 ≤ 8*(9*2)) (Nat.mul_le_mul_left _ (Nat.mul_le_mul lb ends))

/-- The first sizes have a product at least 9/8 times the product
of the squares of the two full endpoint gcds. -/
theorem first_bound {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) :
    9 * (x.gcd y * (x+2).gcd (y+2))^2 ≤ 8 * first x y * first (x+1) (y+1) := by
  have hp : 0 < overlap x y := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ hx)
  apply Nat.le_of_mul_le_mul_right (c:=overlap x y ^ 4) _ (by positivity)
  calc
    _ = (x.gcd y * (x+2).gcd (y+2))^2 * (9 * overlap x y ^ 4) := by ac_rfl
    _ ≤ (x.gcd y * (x+2).gcd (y+2))^2 *
        (8 * (commonGap x y ^ 4 * unused (x+1) (y+1)^2 *
          (unused x y * unused (x+2) (y+2)))) := Nat.mul_le_mul_left _ (weight hx lt same)
    _ = _ := by rw [mul_left_comm _ 8,←first_product hx lt];ac_rfl

/-- Failure on one entire side, allowing 18/17 times the gcd square. -/
theorem first_obstruction {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) :
    18 * (x.gcd y)^2 < 17 * first x y ∨
    18 * ((x+2).gcd (y+2))^2 < 17 * first (x+1) (y+1) := by
  have p := Nat.gcd_pos_of_pos_left y hx
  have q := Nat.gcd_pos_of_pos_left (y+2) (show 0 < x+2 by omega)
  have h := first_bound hx lt same
  rw [mul_pow] at h
  by_contra! small
  have bad := Nat.mul_le_mul small.1 small.2
  have t : 0 < (x.gcd y)^2 * ((x+2).gcd (y+2))^2 := by positivity
  linarith only [t,bad,h]

#print axioms first_product
#print axioms first_bound
#print axioms first_obstruction

end ErdosWoods.Three.Benelux.Shared
