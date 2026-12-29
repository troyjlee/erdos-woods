import Three.BeneluxTightEven
import Three.BeneluxTightAdjacent
import Three.BeneluxSquareOdd
import Three.BeneluxSquareFar

/-!
# The common reverse power 44 requires the exact even gap

For smaller even starts with no exact overlap, the product of the
three gcds saves a factor of 3/2, or one endpoint contributes an
extra power of two. Either improvement suffices up to height 2^250.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 200000
namespace ErdosWoods.Three.Benelux.Tight

private theorem save {g y : ℕ} (small : 3*g < 2*y) (low : y < 2^250) :
    g^1000 < y^999 := by
  apply Nat.lt_of_mul_lt_mul_left (a:=3^1000)
  calc
    _ = (3*g)^1000 := (mul_pow _ _ _).symm
    _ < (2*y)^1000 := Nat.pow_lt_pow_left small (by decide)
    _ = (2^1000*y)*y^999 := by rw [mul_pow,pow_succ' y 999,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _ low.le) (by decide))

private theorem paid {x y i e : ℕ} (hx : 0 < x)
    (low : y^509 ≤ x^645) (top : y < 2^250) (he : 2 ≤ e)
    (even : 2 ∣ x+i ∧ ¬ 4 ∣ x+i ∧ 2 ∣ y+i ∧ ¬ 4 ∣ y+i)
    (fwd : y+i ∣ (x+i)^e) (back : x+i ∣ (y+i)^44) :
    y^(110+(509*(e-1)+645*43)) ≤ ((x+i).gcd (y+i))^(645*(e*44-1)) := by
  have use := even_gain (show 0 < x+i by omega) (by omega) (by decide) even fwd back
  have cost : y^110 ≤ (2^((e-1)*43))^645 := by
    apply (Nat.pow_le_pow_left top.le 110).trans
    rw [←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ (2^((e-1)*43))^645 * (((x+i)^645)^(e-1)*((y+i)^645)^43) := by
      rw [pow_add,pow_add,pow_mul y 509,pow_mul y 645]
      exact Nat.mul_le_mul cost (Nat.mul_le_mul
        (Nat.pow_le_pow_left (low.trans (Nat.pow_le_pow_left (by omega) _)) _)
        (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) _) _))
    _ = (2^((e-1)*43)*(x+i)^(e-1)*(y+i)^43)^645 := by
      rw [mul_pow,mul_pow,mul_assoc,Nat.pow_right_comm (x+i) 645,Nat.pow_right_comm (y+i) 645]
    _ ≤ _ := by
      rw [mul_comm 645,pow_mul ((x+i).gcd (y+i))]
      exact Nat.pow_le_pow_left use _

private theorem short_even {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (high : 2^129 ≤ y) (top : y < 2^250) (even : 2 ∣ y)
    (sep : i+2=j ∨ j+2=i)
    (ne : x.gcd y * (x+1).gcd (y+1) * (x+2).gcd (y+2) ≠ 2*(y-x))
    (small : (x+i).gcd (y+i)*(x+j).gcd (y+j)*(x+k).gcd (y+k) < y)
    (a : x+i ∣ (y+i)^44) (b : x+j ∣ (y+j)^44) (c : x+k ∣ (y+k)^44) : False := by
  have xe : 2 ∣ x := by
    have h : 2 ∈ y.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,by omega⟩
    have eq : x.primeFactors = y.primeFactors := same 0 (by decide)
    exact Nat.dvd_of_mem_primeFactors (eq.symm.subset h)
  have upper := square_cube_sharp hx lt (by omega) hi hj ij sq cube
  have low : y^509 ≤ x^645 := Joint.slope high upper (by decide)
  have limit : ((x+i).gcd (y+i)*(x+j).gcd (y+j)*(x+k).gcd (y+k))^1 < y^1 := by
    simpa only [pow_one] using small
  have F := Joint.term (i:=i) hx low (by decide : 1 ≤ 2) (by decide : 1 ≤ 44)
    (by simpa using sq) (by simpa using a)
  have G := Joint.term (i:=j) hx low (by decide : 1 ≤ 3) (by decide : 1 ≤ 44)
    (by simpa using cube) (by simpa using b)
  have H := Joint.term (i:=k) hx low (by decide : 1 ≤ 7) (by decide : 1 ≤ 44)
    (by simpa using seven) (by simpa using c)
  rcases ordinary_even hx lt xe even hi hj hk ij jk ik sep ne with cheap|left|right
  · have out := Joint.sum (hx.trans lt) (by decide) (by decide) (by decide) (by decide)
      F G H (save cheap top)
    revert out
    decide +kernel
  · have out := Joint.sum (hx.trans lt) (by decide) (by decide) (by decide) (by decide)
      (paid hx low top (by decide) left sq a) G H limit
    revert out
    decide +kernel
  · have out := Joint.sum (hx.trans lt) (by decide) (by decide) (by decide) (by decide)
      F (paid hx low top (by decide) right cube b) H limit
    revert out
    decide +kernel

theorem gap_44 {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^44 ∧ x+j ∣ (y+j)^44 ∧ x+k ∣ (y+k)^44) :
    2 ∣ y ∧ x.gcd y * (x+1).gcd (y+1) * (x+2).gcd (y+2) = 2*(y-x) := by
  by_contra ordinary
  obtain ⟨high,_,near⟩ := no_overlap hx lt same hi hj hk ij jk ik sq cube seven ordinary
  have small : (x+i).gcd (y+i)*(x+j).gcd (y+j)*(x+k).gcd (y+k) < y := by
    by_contra bad
    exact ordinary (exact_gap hx lt hi hj hk ij jk ik bad)
  have sep : i+2=j ∨ j+2=i := by
    have h : ¬ (i+1=j ∨ j+1=i) := fun e => near e back
    omega
  obtain ⟨a,b,c⟩ := back
  have upper : y^9 ≤ 2^13*x^11 := by
    by_cases tall : 2^250 ≤ y
    · exact (far hx lt tall hi hj sep sq cube).trans (Nat.mul_le_mul_right _ (by decide))
    by_cases even : 2 ∣ y
    · exact (short_even hx lt same hi hj hk ij jk ik sq cube seven high.le
        (by omega) even sep (fun eq => ordinary ⟨even,eq⟩) small a b c).elim
    exact far_odd hx lt high.le even hi hj sep sq cube
  have limit : ((x+i).gcd (y+i)*(x+j).gcd (y+j)*(x+k).gcd (y+k))^1 < y^1 := by
    simpa only [pow_one] using small
  have low : y^1148 ≤ x^1419 := Joint.slope high.le upper (by decide)
  have out := Joint.exponents hx lt (by decide) low (by decide) (by decide) (by decide)
    sq cube seven a b c (by decide) limit
  revert out
  decide +kernel

#print axioms gap_44
end ErdosWoods.Three.Benelux.Tight
