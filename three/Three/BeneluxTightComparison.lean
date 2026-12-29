import Three.BeneluxSquareFar
import Three.BeneluxTightGap
import Three.BeneluxTightAdjacent

/-!
# A direct comparison of the starts under the common reverse cap 41

The three denominators in the joint divisibilities are 81, 122, 286.
Scaling to their least common multiple retains the entire contribution
of each gcd. The proof only manipulates powers symbolically.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1413126
set_option maxHeartbeats 1500000
namespace ErdosWoods.Three.Benelux.Tight

private theorem lift {x y i e w : ℕ} (hx : 0 < x)
    (he : 0 < e) (scale : (e*41-1)*w = 1413126)
    (a : y+i ∣ (x+i)^e) (b : x+i ∣ (y+i)^41) :
    x^((e-1)*w)*y^(40*w) ≤ ((x+i).gcd (y+i))^1413126 := by
  have bound : x^(e-1)*y^40 ≤ ((x+i).gcd (y+i))^(e*41-1) :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : x ≤ x+i) _)
      (Nat.pow_le_pow_left (by omega : y ≤ y+i) _)).trans
      (Nat.le_of_dvd (Nat.pow_pos (Nat.gcd_pos_of_pos_left _ (by omega)))
        (joint_power he (by decide) a b))
  rw [pow_mul,pow_mul,←mul_pow,←scale,pow_mul _ (e*41-1)]
  exact Nat.pow_le_pow_left bound _

theorem comparison {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^41 ∧ x+j ∣ (y+j)^41 ∧ x+k ∣ (y+k)^41) :
    x^70258 < 2^1413126*y^54326 := by
  obtain ⟨r,s,t⟩ := back
  have a := lift (w:=17446) hx (by decide) (by decide) sq r
  have b := lift (w:=11583) hx (by decide) (by decide) cube s
  have c := lift (w:=4941) hx (by decide) (by decide) seven t
  have ab := Nat.mul_le_mul a b
  rw [mul_mul_mul_comm,←pow_add,←pow_add] at ab
  have h := Nat.mul_le_mul ab c
  rw [←mul_pow,←mul_pow] at h
  have big := h.trans_lt (Nat.pow_lt_pow_left (product hx lt hi hj hk ij jk ik) (by decide))
  rw [mul_mul_mul_comm,←pow_add,←pow_add] at big
  apply (Nat.mul_lt_mul_right (Nat.pow_pos (hx.trans lt) (n:=1358800))).mp
  rw [mul_assoc,←pow_add]
  rw [mul_pow] at big
  exact big

private theorem smaller {x y C D : ℕ}
    (hi : y < 2^D) (cost : 1413126+D*54326 ≤ C*70258)
    (bound : x^70258 < 2^1413126*y^54326) : x < 2^C := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 70258 ≠ 0)).mp
  apply bound.trans_le
  calc
    _ ≤ 2^1413126*(2^D)^54326 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi.le _)
    _ = 2^(1413126+D*54326) := by rw [←pow_mul,←pow_add]
    _ ≤ _ := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) cost

theorem smaller_ceiling {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^41 ∧ x+j ∣ (y+j)^41 ∧ x+k ∣ (y+k)^41) :
    x < 2^642 :=
  smaller (gap_ceiling hx lt hi hj hk ij jk ik sq cube seven back) (by decide)
    (comparison hx lt hi hj hk ij jk ik sq cube seven back)

theorem adjacent_smaller {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^41 ∧ x+j ∣ (y+j)^41 ∧ x+k ∣ (y+k)^41)
    (near : i+1=j ∨ j+1=i) : x < 2^382 :=
  smaller (adjacent_ceiling hx lt hi hj hk ij jk ik sq cube seven near back) (by decide)
    (comparison hx lt hi hj hk ij jk ik sq cube seven back)

/-- Either the larger start is below the threshold needed for the
two-step comparison, or the 11/9 estimate holds in every orientation. -/
theorem uniform_height {x y i j : ℕ} (hx : 0 < x) (lt : x < y)
    (hi : i < 3) (hj : j < 3) (ij : i ≠ j)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) :
    y < 2^250 ∨ y^9 ≤ 2^10*x^11 := by
  by_cases big : 2^250 ≤ y
  · right
    rcases (show i+1=j ∨ j+1=i ∨ i+2=j ∨ j+2=i by omega) with a|a|a
    · exact adjacent hx (by omega) hi (.inl a) sq cube
    · exact adjacent hx (by omega) hi (.inr a) sq cube
    · exact (far hx lt big hi hj a sq cube).trans (Nat.mul_le_mul_right _ (by decide))
  exact .inl (lt_of_not_ge big)

/-- The previous adjacent bounds now apply at either separation. -/
theorem uniform_ceiling {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^41 ∧ x+j ∣ (y+j)^41 ∧ x+k ∣ (y+k)^41) :
    y < 2^468 := by
  rcases (show i+1=j ∨ j+1=i ∨ i+2=j ∨ j+2=i by omega) with a|a|a
  · exact adjacent_ceiling hx lt hi hj hk ij jk ik sq cube seven (.inl a) back
  · exact adjacent_ceiling hx lt hi hj hk ij jk ik sq cube seven (.inr a) back
  by_contra! high
  obtain ⟨r,s,t⟩ := back
  have limit := Joint.overhead (by decide) high (product hx lt hi hj hk ij jk ik)
  have upper := far hx lt (by omega) hi hj a sq cube
  have low : y^4203 ≤ x^5148 := Joint.slope high upper (by decide)
  have out := Joint.exponents hx lt (by decide) low (by decide) (by decide) (by decide)
    sq cube seven r s t (by decide) limit
  revert out
  decide +kernel

theorem uniform_smaller {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^41 ∧ x+j ∣ (y+j)^41 ∧ x+k ∣ (y+k)^41) :
    x < 2^382 :=
  smaller (uniform_ceiling hx lt hi hj hk ij jk ik sq cube seven back) (by decide)
    (comparison hx lt hi hj hk ij jk ik sq cube seven back)

#print axioms uniform_smaller
#print axioms comparison
#print axioms adjacent_smaller
end ErdosWoods.Three.Benelux.Tight
