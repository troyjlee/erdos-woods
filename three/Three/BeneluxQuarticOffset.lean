import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A square near the fourth-degree approximation

For A ≡ 1 mod 8, test the possible positive offsets i with A*i ≤ 30000.
There are 18,975 pairs. The signed difference between the two squares
would have to divide 8 A⁸.
-/

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
namespace ErdosWoods.Three.Benelux.Dividing.Nine

def approxFour (A : ℤ) : ℤ := A^4+8*A^3-32*A^2+256*A-2560

private def rejects (A i : ℤ) : Bool :=
  8*A^8 % (A^8+16*A^7-(approxFour A+i)^2) != 0

private def row (a : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => rejects a (i+1:ℕ) && row a i

private def rows : ℕ → Bool
  | 0 => true
  | n+1 => row (129+8*n) (30000/(129+8*n)) && rows n

private theorem checked : rows 3734 = true := by decide +kernel

private theorem row_at {a i N : ℕ} (p : 0<i) (le : i≤N) (hit : row a N = true) :
    rejects a i = true := by
  induction N with
  | zero => omega
  | succ n ih =>
    rw [row,Bool.and_eq_true] at hit
    by_cases z : i=n+1
    · rw [z];exact hit.1
    exact ih (by omega) hit.2

private theorem rows_at {n N : ℕ} (le : n<N) (hit : rows N = true) :
    row (129+8*n) (30000/(129+8*n)) = true := by
  induction N with
  | zero => omega
  | succ k ih =>
    rw [rows,Bool.and_eq_true] at hit
    by_cases z : n=k
    · rw [z];exact hit.1
    exact ih (by omega) hit.2

theorem offset_exclusion {A i : ℤ} (ap : 129≤A) (res : A%8=1) (ip : 0<i)
    (small : A*i≤30000) : ¬ A^8+16*A^7-(approxFour A+i)^2 ∣ 8*A^8 := by
  have bound : A≤30000 := by nlinarith only [small,ap,show 1≤i by omega]
  let n := (A.toNat-129)/8
  have a : (↑(129+8*n:ℕ):ℤ)=A := by unfold n;omega
  have l : i.toNat≤30000/(129+8*n) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    zify
    rw [Int.toNat_of_nonneg ip.le]
    push_cast at a
    rw [a,mul_comm];exact small
  have h := row_at (by omega) l (rows_at (by omega) checked)
  rw [a,Int.toNat_of_nonneg ip.le] at h
  intro div
  unfold rejects at h
  rw [Int.emod_eq_zero_of_dvd div] at h
  contradiction

#print axioms offset_exclusion
end ErdosWoods.Three.Benelux.Dividing.Nine
