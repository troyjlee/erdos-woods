import Three.BeneluxFifthDivisors

/-!
# The short interval near a zero of the comparison polynomial

For d = 14336 - u the leading two terms of twice the quotient are
d A⁵ + (8d - 172032) A⁴. When |k| ≤ (A/8)⁵ we only need to check
the last forty-one integers up to 172044 / d.
-/

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Fifth

private def column (u a : ℕ) : Bool :=
  decide (a<129) || a%8 != 1 || test u a

private def segment (u a : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => column u (a-i) && segment u a i

private def narrowRows : ℕ → Bool
  | 0 => true
  | d+1 => segment (14336-(d+1)) (172044/(d+1)) 41 && narrowRows d

private theorem narrowChecked : narrowRows 1386 = true := by decide +kernel

private theorem getSeg {d n : ℕ} (p : 0<d) (le : d≤n) (h : narrowRows n = true) :
    segment (14336-d) (172044/d) 41 = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [narrowRows,Bool.and_eq_true] at h
    by_cases e : d=n+1
    · rw [e];exact h.1
    exact ih (by omega) h.2

private theorem getCol {u a i n : ℕ} (le : i<n) (h : segment u a n = true) :
    column u (a-i) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [segment,Bool.and_eq_true] at h
    by_cases e : i=n
    · rw [e];exact h.1
    exact ih (by omega) h.2

theorem narrowTest {A d : ℕ} (p : 0<d) (le : d≤1386) (ap : 129≤A) (res : A%8=1)
    (lo : 172020≤(A+15)*d) (hi : A*d≤172044) : test (14336-d : ℕ) A = true := by
  have a := (Nat.le_div_iff_mul_le p).mpr hi
  have b : 172044/d≤A+40 := by
    have h := Nat.div_mul_le_self 172044 d
    apply le_of_mul_le_mul_right _ p
    linarith only [lo,h,p]
  have t := getCol (i:=172044/d-A) (by omega) (getSeg p le narrowChecked)
  rw [show 172044/d-(172044/d-A)=A by omega] at t
  simpa [column,res,ap.not_gt] using t

#print axioms narrowTest
end ErdosWoods.Three.Benelux.Dividing.Nine.Fifth
