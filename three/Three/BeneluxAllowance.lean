import Three.BeneluxFirstReduction
import Three.BeneluxMiddleHeight

/-!
# A relaxed size test using the height of the opposite column

The least multiplier M with X² dividing MY gives a lower bound
1 + floor(X/M³) on C². It is available on both sides of the
triple. The constants for even endpoints have product 18,
which accommodates the common factor of two since 16*18 < 17².
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Shared
open Reduced

def allowance (X Y : ℕ) := 1 + X / low (X^2) Y ^ 3
def coefficient (b : ℕ) := if 2 ∣ b then if 4 ∣ b then 6 else 3 else 17

theorem allowance_bound {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) :
    allowance (x+1) (y+1) ≤ commonGap x y ^ 2 := by
  let X := x+1
  let Y := y+1
  let M := low (X^2) Y
  have mp : 0 < M := low_pos (by unfold X; positivity)
  have d : X^2 ∣ Y*M := by
    refine ⟨high (X^2) Y,?_⟩
    calc
      _ = (Nat.gcd (X^2) Y * high (X^2) Y) * M := by rw [high_mul]
      _ = (Nat.gcd (X^2) Y * M) * high (X^2) Y := mul_right_comm _ _ _
      _ = _ := by unfold M; rw [low_mul]
  have h := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (n:=3) mp)).mpr (middle_height hx lt same mp d)
  unfold allowance
  rw [add_comm]
  exact h

private theorem factors {x y : ℕ} (hx : 0 < x) :
    coefficient y * coefficient (y+2) * overlap x y ^ 4 ≤ 17^2 ∧
    (coefficient y * coefficient (y+2) * overlap x y ^ 4 = 17^2 →
      coefficient y = 17 ∧ coefficient (y+2) = 17 ∧ overlap x y = 1) := by
  have hp : 0 < overlap x y := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left y hx)
  have hy : overlap x y ∣ y := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have d : overlap x y ∣ 2 := by
    have h : overlap x y ∣ y+2 := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
    simpa using Nat.dvd_sub h hy
  have alt : overlap x y = 1 ∨ overlap x y = 2 := by
    have := Nat.le_of_dvd (by decide : 0 < 2) d
    omega
  unfold coefficient
  rcases alt with t|t
  · rw [t]; split_ifs <;> norm_num
  · rw [t] at hy ⊢
    split_ifs <;> norm_num <;> omega

theorem transfer_gap_bound {U V C D H A B : ℕ}
    (cp : 0 < C) (eq : D*H=V*C) (allow : A ≤ C^2)
    (test : 17*D^2 ≤ B*U^2*A) :
    17*V^2 ≤ B*U^2*H^2 := by
  apply Nat.le_of_mul_le_mul_right (c:=C^2) _ (by positivity)
  calc
    _ = 17*(V*C)^2 := by ring
    _ = 17*D^2*H^2 := by rw [←eq,mul_pow,mul_assoc]
    _ ≤ B*U^2*C^2*H^2 :=
      Nat.mul_le_mul_right _ (test.trans (Nat.mul_le_mul_left _ allow))
    _ = _ := by ring

theorem size_obstruction {x y A : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (allow : A ≤ commonGap x y ^ 2) :
    coefficient y * (x.gcd y)^2 * A < 17 * gap x y ^ 2 ∨
    coefficient (y+2) * ((x+2).gcd (y+2))^2 * A <
      17 * gap (x+1) (y+1) ^ 2 := by
  by_contra! ok
  have xp : 0 < x := by omega
  have cp : 0 < commonGap x y := Nat.gcd_pos_of_pos_left _ (gap_pos lt)
  obtain ⟨p,q⟩ := overlaps (y:=y) xp
  have l := transfer_gap_bound cp p allow ok.1
  have r := transfer_gap_bound cp q allow ok.2
  have u := Nat.gcd_pos_of_pos_left y xp
  have v := Nat.gcd_pos_of_pos_left (y+2) (show 0 < x+2 by omega)
  obtain ⟨le,t⟩ := factors (y:=y) xp
  have ge : 17^2 ≤ coefficient y * coefficient (y+2) * overlap x y ^ 4 := by
    apply Nat.le_of_mul_le_mul_right (c:=(x.gcd y)^2 * ((x+2).gcd (y+2))^2) _ (by positivity)
    linarith only [Nat.mul_le_mul l r]
  obtain ⟨a,b,h⟩ := t (Nat.le_antisymm le ge)
  rw [a,h] at l
  rw [b,h] at r
  have g : x.gcd y = (x+2).gcd (y+2) := by
    apply (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
    linarith only [l,r]
  apply oddGcd_ne xp (by omega : 2 < y) (same 0 (by decide)) (same 2 (by decide))
  unfold oddGcd
  rw [g]

theorem allowance_obstruction {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) :
    coefficient y * (x.gcd y)^2 * allowance (x+1) (y+1) < 17 * gap x y ^ 2 ∨
    coefficient (y+2) * ((x+2).gcd (y+2))^2 * allowance (x+1) (y+1) <
      17 * gap (x+1) (y+1) ^ 2 := by
  exact size_obstruction hx lt same (allowance_bound (by omega) lt same)

/-- One inequality per pair, with no search over auxiliary powers. -/
theorem allowance_sufficient
    (test : ∀ a b : ℕ, 1 < a → a < b → 6 ∣ b-a →
      a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
      17 * gap a b ^ 2 ≤
        min (coefficient b * (a.gcd b)^2 * allowance (a+1) (b+1))
          (coefficient (b+1) * ((a+1).gcd (b+1))^2 * allowance a b)) :
    ∀ x y : ℕ, (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → x = y := by
  apply of_ordered
  intro x y hx lt hy same
  have a : x.primeFactors = y.primeFactors := same 0 (by decide)
  have b := same 1 (by decide)
  have c := same 2 (by decide)
  obtain ⟨p,pr,d⟩ := Nat.exists_prime_and_dvd (show y ≠ 1 by omega)
  have dd := Nat.dvd_of_mem_primeFactors (a.symm.subset
    (Nat.mem_primeFactors.mpr ⟨pr,d,by omega⟩))
  have h := pr.one_lt.trans_le (Nat.le_of_dvd hx dd)
  have six := gap_six hx same
  rcases allowance_obstruction h lt same with l|r
  · exact l.not_ge (le_min_iff.mp (test x y h lt six a b)).1
  exact r.not_ge (le_min_iff.mp
    (test (x+1) (y+1) (by omega) (by omega) (by simpa using six) b c)).2

#print axioms allowance_bound
#print axioms allowance_obstruction
#print axioms allowance_sufficient

end ErdosWoods.Three.Benelux.Shared
