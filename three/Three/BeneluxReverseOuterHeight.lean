import Three.BeneluxReverseCost

/-! The two seventh-power costs and middle reverse gain control the slope. -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reverse.Outer

private theorem total {x y a b c : ℕ} (prod : a*b*c < 2*y)
    (ha : x^3*y ≤ a^7) (hb : 2*x ≤ b^2) (hc : x^3*y ≤ c^7) :
    x^19 < 128*y^10 := by
  apply Nat.lt_of_mul_lt_mul_right (a := 2^7*y^4)
  calc
    _ = (x^3*y)^2 * (2*x)^7 * (x^3*y)^2 := by ring
    _ ≤ (a^7)^2 * (b^2)^7 * (c^7)^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ha 2)
        (Nat.pow_le_pow_left hb 7)) (Nat.pow_le_pow_left hc 2)
    _ = (a*b*c)^14 := by ring
    _ < (2*y)^14 := Nat.pow_lt_pow_left prod (by decide)
    _ = _ := by ring

private theorem seven {x y : ℕ} (hx : 0 < x) (r : x ∣ y^2) (f : y ∣ x^4) :
    x^3*y ≤ (x.gcd y)^7 := by
  have h := bidirectional hx r (by decide : 1 ≤ 4) (by simpa using f)
  rw [pow_one] at h
  exact Nat.le_of_dvd (Nat.pow_pos (Nat.gcd_pos_of_pos_left y hx)) h

theorem joint {x y : ℕ} (hx : 100 ≤ x) (lt : x < y)
    (same : (x+1).primeFactors = (y+1).primeFactors)
    (r₀ : x ∣ y^2) (r₁ : x+1 ∣ (y+1)^2) (r₂ : x+2 ∣ (y+2)^2)
    (a : y ∣ x^4) (c : y+2 ∣ (x+2)^4) :
    (x+1)^19 ≤ 256*(y+1)^10 := by
  have pos : 0 < x := by omega
  have mid := reverse_square (by omega) (by omega) same r₁
  have third := seven (by omega) r₂ c
  have t := total (product pos lt) (seven pos r₀ a)
    ((Nat.mul_le_mul_left 2 (Nat.le_succ x)).trans mid)
    ((Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_right x 2) 3)
      (Nat.le_add_right y 2)).trans third)
  have high := Nat.pow_le_pow_left (show 100*(x+1) ≤ 101*x by omega) 19
  rw [mul_pow, mul_pow] at high
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (100:ℕ)^19)
  nlinarith only [high,t,Nat.pow_le_pow_left (Nat.le_succ y) 10,Nat.zero_le (y^10)]

theorem scales {X Y d : ℕ} (high : 2^56 ≤ Y) (h : X^19 ≤ 256*Y^10)
    (pos : 0 < X) (slope : d*Y ≤ 9*X^2) :
    1000*d^2 ≤ X ∧ d^4 ≤ 3*X := by
  by_cases dz : d=0
  · subst d; simp
  have lo := (Nat.mul_le_mul_right Y (show 1 ≤ d by omega)).trans slope
  rw [one_mul] at lo
  have big : 80000000 ≤ X := by
    by_contra! bad
    have := Nat.pow_le_pow_left bad.le 2
    omega
  have t : d^10 ≤ (256*9^10)*X := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos pos (n:=19))
    have h₁ := Nat.pow_le_pow_left slope 10
    nlinarith only [h₁,Nat.mul_le_mul_left (d^10) h]
  have t' : d^4 ≤ 3*X := by
    apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
    have low := Nat.mul_le_mul_right (X^2) (Nat.pow_le_pow_left big 3)
    nlinarith only [low,Nat.pow_le_pow_left t 2,Nat.zero_le (X^2)]
  refine ⟨?_, t'⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  nlinarith only [t',Nat.mul_le_mul_right X big,pos]

#print axioms joint
#print axioms scales
end ErdosWoods.Three.Benelux.Reverse.Outer
