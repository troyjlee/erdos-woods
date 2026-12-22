module

public import Grid.Comparison.CRTCompute
public import Grid.Comparison.FourPrefix
import Mathlib.Data.Nat.ModEq

/-!
# Separating two prime powers at once for all choices of offsets

Let `A` divide `y+i`, say `y+i = zA` with `1 ≤ z ≤ K`. If
`m` divides `y+j` then `z(A b) + j b ≡ i b` modulo `m`. A small
multiple `A b` far enough from both ends of a period therefore
eliminates all possible `z`. The untrusted generator obtains such
multipliers from the Euclidean algorithm.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.CRT

private theorem no_small {i j z K b m d : ℕ} (hi : i < 4) (hj : j < 4)
    (hz : 1 ≤ z) (hk : z ≤ K) (hd : 3*b+1 ≤ d) (he : K*d+(3*b+1) ≤ m)
    (h : z*d + j*b ≡ i*b [MOD m]) : False := by
  have le := Nat.mul_le_mul_right d hk
  have l := Nat.mul_le_mul_right d hz
  have il := Nat.mul_le_mul_right b (show i ≤ 3 by omega)
  have jl := Nat.mul_le_mul_right b (show j ≤ 3 by omega)
  rw [one_mul] at l
  have := h.eq_of_lt_of_lt (by omega) (by omega)
  omega

theorem separate_sound {A K b m y i j : ℕ} (ok : separate A K b m = true)
    (ha : 0 < A) (hm : 0 < m) (hy : 0 < y) (hi : i < 4) (hj : j < 4)
    (hiA : A ∣ y+i) (hjm : m ∣ y+j) (small : (y+i)/A ≤ K) : False := by
  obtain ⟨z,hz⟩ := hiA
  rw [hz, Nat.mul_div_cancel_left _ ha] at small
  have pos : 1 ≤ z := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at hz; omega
  let r := A*b % m
  have h : z*r + j*b ≡ i*b [MOD m] := by
    refine (((Nat.mod_modEq (A*b) m).mul_left z).add_right (j*b)).trans ?_
    rw [← mul_assoc, mul_comm z, ← hz, ← add_mul, add_right_comm, add_mul]
    simpa only [zero_mul,zero_add] using
      (((Nat.modEq_zero_iff_dvd.mpr hjm).mul_right b).add_right (i*b))
  change (let s := bif Nat.ble (r+r) m then r else m-r
          Nat.ble (3*b+1) s && Nat.ble (K*s+(3*b+1)) m) = true at ok
  dsimp only at ok
  cases hside : Nat.ble (r+r) m <;>
    simp only [hside, Bool.cond_true, Bool.cond_false, Bool.and_eq_true,Nat.ble_eq] at ok
  · have hr : r ≤ m := (Nat.mod_lt _ hm).le
    apply no_small hj hi pos small ok.1 ok.2
    apply Nat.ModEq.add_left_cancel' (z*r)
    rw [← add_assoc, ← mul_add, Nat.add_sub_of_le hr]
    exact (by simpa only [zero_add] using
      ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left m z)).add_right (i*b)) :
      z*m+i*b ≡ i*b [MOD m]).trans h.symm

  · exact no_small hi hj pos small ok.1 ok.2 h

theorem wide_sound {g A K first width bits n t : ℕ} (ok : wide g A K first width bits n = true)
    (hlo : first ≤ t) (hhi : t < first+n) :
    ∃ b, separate A K b (atIndex t ^ g) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [wide] at ok
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ok
    by_cases ht : t = first + n
    · subst t
      exact ⟨_,h₁⟩
    · exact ih h₂ (by omega)

end ErdosWoods.Comparison.Four.CRT
