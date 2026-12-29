import Three.BeneluxReducedSigns
import Three.BeneluxDependent

/-!
# A gap principle for the two oriented exterior products

For arbitrary powers X^m and Y^n in the central column, reduce their
ratio to U/V. Failure of the corresponding exterior inequality puts a
lower bound on the separation of U and V when m,n have like parity.
Unlike parity gives a sum condition on one side and a difference
condition on the other.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reduced

def spread (U V : ℕ) := U-V+(V-U)

def width (X Y m n : ℕ) := spread (low (X^m) (Y^n)) (high (X^m) (Y^n))

theorem spread_dvd {U V q : ℕ} (e : U ≡ V [MOD q]) :
    q ∣ spread U V := by
  unfold spread
  rcases le_total U V with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add]
    exact (Nat.modEq_iff_dvd' h).mp e
  · rw [Nat.sub_eq_zero_of_le h,add_zero]
    exact (Nat.modEq_iff_dvd' h).mp e.symm

theorem width_pos {X Y m n : ℕ} (ne : X^m ≠ Y^n) : 0 < width X Y m n := by
  have d : low (X^m) (Y^n) ≠ high (X^m) (Y^n) := by
    intro e
    have h := congrArg ((X^m).gcd (Y^n) * ·) e
    rw [low_mul,high_mul] at h
    exact ne h
  unfold width spread
  omega

theorem width_eq (X Y m n : ℕ) :
    (X^m).gcd (Y^n) * width X Y m n = spread (X^m) (Y^n) := by
  unfold width spread
  rw [mul_add,Nat.mul_sub,Nat.mul_sub,low_mul,high_mul]

/-- An upper exterior exception requires wide separation at every
like-parity ratio and a large numerator plus denominator otherwise. -/
theorem upper_exception {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors) (right : (a+1).primeFactors = (b+1).primeFactors)
    (bad : oddRad b < upper a b) {m n : ℕ} (nz : m ≠ 0 ∨ n ≠ 0) :
    (a+1)^m ≠ (b+1)^n ∧
    (m%2 = n%2 → a.gcd b * oddRad b < width (a+1) (b+1) m n) ∧
    (m%2 ≠ n%2 → oddRad b < low ((a+1)^m) ((b+1)^n) + high ((a+1)^m) ((b+1)^n)) := by
  have ne : (a+1)^m ≠ (b+1)^n := by
    intro e
    have ch := dependent_bound (i:=1) ha lt left right (by decide) nz e
    exact bad.not_ge ((Nat.gcd_le_left _ (Nat.pos_of_dvd_of_pos
      ((dvd_mul_left _ _).trans (gap_dvd a b)) (Nat.sub_pos_of_lt lt))).trans
      (ch.trans (min_le_left _ _)))
  have sign := upper_signs lt
  refine ⟨ne,fun par => ?_,fun diff => ?_⟩
  · exact (Nat.mul_lt_mul_of_pos_left bad (Nat.gcd_pos_of_pos_left b ha)).trans_le
      (Nat.le_of_dvd (width_pos ne) (spread_dvd (sign.combined par)))
  · exact bad.trans_le (Nat.le_of_dvd
      (Nat.add_pos_left (low_pos (pow_pos (by omega : 0<a+1) _)) _) (sign.opposite diff))

/-- At the lower exterior position the difference test works at all
ratios. For like parity the full second gcd is an extra factor. -/
theorem lower_exception {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors) (right : (a+1).primeFactors = (b+1).primeFactors)
    (bad : oddRad (b+1) < lower a b) {m n : ℕ} (nz : m ≠ 0 ∨ n ≠ 0) :
    a^m ≠ b^n ∧ oddRad (b+1) < width a b m n ∧
    (m%2 = n%2 → oddRad (b+1) * (a+1).gcd (b+1) < width a b m n) := by
  have ne : a^m ≠ b^n := by
    intro e
    have ch := dependent_bound (i:=0) ha lt left right (by decide) nz e
    exact bad.not_ge ((Nat.gcd_le_left _ (Nat.pos_of_dvd_of_pos
      ((dvd_mul_left _ _).trans (gap_dvd a b)) (Nat.sub_pos_of_lt lt))).trans
      (ch.trans (min_le_right _ _)))
  have sign := lower_signs ha lt
  exact ⟨ne,bad.trans_le (Nat.le_of_dvd (width_pos ne) (spread_dvd (sign.positive m n))),
    fun par => (Nat.mul_lt_mul_of_pos_right bad (Nat.gcd_pos_of_pos_left (b+1)
      (by omega : 0<a+1))).trans_le
        (Nat.le_of_dvd (width_pos ne) (spread_dvd (sign.combined par)))⟩

/-- One small ratio certifies the upper oriented bound. -/
theorem upper_test {a b m n : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors) (right : (a+1).primeFactors = (b+1).primeFactors)
    (nz : m ≠ 0 ∨ n ≠ 0)
    (small : if m%2=n%2 then width (a+1) (b+1) m n ≤ a.gcd b * oddRad b
      else low ((a+1)^m) ((b+1)^n) + high ((a+1)^m) ((b+1)^n) ≤ oddRad b) :
    (fresh a b).gcd (b+2) ≤ oddRad b := by
  by_contra! bad
  obtain ⟨_,h,k⟩ := upper_exception ha lt left right bad nz
  split at small
  · exact (h ‹_›).not_ge small
  · exact (k ‹_›).not_ge small

/-- One small ratio certifies the lower oriented bound. -/
theorem lower_test {a b m n : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors) (right : (a+1).primeFactors = (b+1).primeFactors)
    (nz : m ≠ 0 ∨ n ≠ 0)
    (small : width a b m n ≤ oddRad (b+1)*(if m%2=n%2 then (a+1).gcd (b+1) else 1)) :
    (fresh a b).gcd (b-1) ≤ oddRad (b+1) := by
  by_contra! bad
  obtain ⟨_,h,k⟩ := lower_exception ha lt left right bad nz
  split at small
  · exact (k ‹_›).not_ge small
  · rw [mul_one] at small
    exact h.not_ge small

#print axioms upper_test
#print axioms lower_test
end ErdosWoods.Three.Benelux.Reduced
