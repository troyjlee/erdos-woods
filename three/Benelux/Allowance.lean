import Benelux.Main
import Three.BeneluxAllowance
import Three.BeneluxInitial

/-!
# The relaxed size inequality at large height

The two-sum argument bounds every fixed multiple of the reduced
gap by each radical once the larger entry is sufficiently large.
Taking the multiple three proves the relaxed size inequality.
-/

set_option autoImplicit false
set_option exponentiation.threshold 5000
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux
open Reduced Shared

theorem scaled_gap {n K a b : ℕ} (hn : 152 ≤ n) (hk : 0 < K)
    (ha : 0 < a) (lt : a < b) (hb : K^4107 < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (large : (K*thresholdAt n)^37 ≤ b^31) :
    K*gap a b < min (rad b) (rad (b+1)) := by
  by_contra! bad
  obtain ⟨x,y,z,hx,hy,eq,cop,high,small⟩ :=
    witness_scaled hk ha lt hb left right bad
  have low : z < thresholdAt n :=
    lt_of_not_ge fun h => small.not_ge (abc_bound_strong hn hx hy eq cop h)
  exact (Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_left low hk)
    (by decide : 37 ≠ 0)).not_ge (large.trans high)

set_option exponentiation.threshold 9000 in
private theorem above_three {n : ℕ} (hn : 152 ≤ n) :
    3^4107 < thresholdAt n := by
  calc
    _ ≤ (2^2)^4107 := Nat.pow_le_pow_left (by decide) _
    _ = 2^8214 := (pow_mul (2:ℕ) 2 4107).symm
    _ < 2^(2^(2^n : ℕ) : ℕ) := Nat.pow_lt_pow_right (by decide)
      (lt_of_lt_of_le (by decide : 8214 < 2^(2^4 : ℕ))
        (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
          ((by decide : 4 ≤ 152).trans hn))))

private theorem test_side {D x y X Y : ℕ} (xp : 0 < x)
    (same : x.primeFactors = y.primeFactors) (le : 3*D < rad y) :
    17*D^2 ≤ coefficient y * (x.gcd y)^2 * allowance X Y := by
  have dvd : rad y ∣ x.gcd y := by
    refine Nat.dvd_gcd ?_ (Nat.prod_primeFactors_dvd _)
    unfold rad
    rw [←same]
    exact Nat.prod_primeFactors_dvd x
  have bound := le.le.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left y xp) dvd)
  have price : 3 ≤ coefficient y := by unfold coefficient; split_ifs <;> decide
  calc
    _ ≤ 3*(3*D)^2 := by nlinarith
    _ ≤ coefficient y * (x.gcd y)^2 := Nat.mul_le_mul price (Nat.pow_le_pow_left bound _)
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by unfold allowance; positivity)

theorem allowance_large {n a b : ℕ} (hn : 152 ≤ n) (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (large : (3*thresholdAt n)^37 ≤ b^31) :
    17 * gap a b ^ 2 ≤
      min (coefficient b * (a.gcd b)^2 * allowance (a+1) (b+1))
        (coefficient (b+1) * ((a+1).gcd (b+1))^2 * allowance a b) := by
  have big : 3^4107 < b := by
    by_contra! h
    have t := h.trans_lt (above_three hn)
    have u := t.trans_le (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))
    exact (Nat.pow_lt_pow_left u (by decide : 31 ≠ 0)).not_ge
      ((Nat.pow_le_pow_right ((ha.trans lt).trans u) (by decide : 31 ≤ 37)).trans large)
  obtain ⟨l,r⟩ := lt_min_iff.mp (scaled_gap hn (by decide : 0 < 3) ha lt big left right large)
  exact le_min (test_side ha left l) (test_side (Nat.succ_pos a) right r)

#print axioms scaled_gap
#print axioms allowance_large

/-- Only the indicated bounded interval of pairs needs the new inequality.
Below it we use the initial bound on the fresh primes of both overlaps. -/
theorem allowance_interval {n : ℕ} (hn : 152 ≤ n)
    (test : ∀ a b : ℕ, 1 < a → a < b → 6 ∣ b-a →
      a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
      1000000000 ≤ b → b^31 < (3*thresholdAt n)^37 →
      17 * gap a b ^ 2 ≤
        min (coefficient b * (a.gcd b)^2 * allowance (a+1) (b+1))
          (coefficient (b+1) * ((a+1).gcd (b+1))^2 * allowance a b)) :
    ∀ x y : ℕ, (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → x = y := by
  apply of_ordered
  intro x y hx lt hy same
  have a : x.primeFactors = y.primeFactors := same 0 (by decide)
  have b := same 1 (by decide)
  have c := same 2 (by decide)
  have big : 1000000000 ≤ y := by
    by_contra! small
    rcases obstruction lt hy a.symm.subset c.symm.subset with l|r
    · exact l.not_ge ((initial_bound hx lt a b small.le).trans (min_le_left _ _))
    exact r.not_ge ((initial_bound (by omega) (by omega) b c small).trans (min_le_right _ _))
  obtain ⟨p,pr,d⟩ := Nat.exists_prime_and_dvd (show y ≠ 1 by omega)
  have dd := Nat.dvd_of_mem_primeFactors (a.symm.subset
    (Nat.mem_primeFactors.mpr ⟨pr,d,by omega⟩))
  have h := pr.one_lt.trans_le (Nat.le_of_dvd hx dd)
  have six := gap_six hx same
  rcases allowance_obstruction h lt same with l|r
  · apply l.not_ge
    rcases lt_or_ge (y^31) ((3*thresholdAt n)^37) with low|high
    · exact (le_min_iff.mp (test x y h lt six a b big low)).1
    exact (le_min_iff.mp (allowance_large hn hx lt a b high)).1
  apply r.not_ge
  rcases lt_or_ge ((y+1)^31) ((3*thresholdAt n)^37) with low|high
  · exact (le_min_iff.mp (test (x+1) (y+1) (by omega) (by omega)
      (by simpa using six) b c (by omega) low)).2
  exact (le_min_iff.mp (allowance_large hn (by omega) (by omega) b c high)).2

#print axioms allowance_interval

end ErdosWoods.Three.Benelux
