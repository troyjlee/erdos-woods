import Three.Bridge.SylvesterShift

/-!
# Orders in a Sylvester determinant

Column offsets are two copies of 0,…,n−1. The sums of the coefficient
indices in any nonzero determinant term equal n². If the j-th coefficient
has order at least (D−j)₊, compare with the difference of the ramps
(2D−row)₊ and (D−column offset)₊. This gives D² total order whenever
D ≤ n, instead of using a common ideal only on the first few rows.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace ErdosWoods.Three.Bridge.Resultant
open Polynomial

variable {n : ℕ}

def offset (i : Fin (n+n)) : ℕ := Fin.addCases (fun j => j.val) (fun j => j.val) i

theorem offset_sum (n : ℕ) (f : ℕ → ℕ) :
    (∑ i : Fin (n+n), f (offset i)) = 2 * ∑ i ∈ Finset.range n, f i := by
  rw [Fin.sum_univ_add]
  simp only [offset,Fin.addCases_left,Fin.addCases_right,Fin.sum_univ_eq_sum_range,two_mul]

def jump (π : Equiv.Perm (Fin (n+n))) (i : Fin (n+n)) := (π i).val - offset i

theorem jump_sum (π : Equiv.Perm (Fin (n+n))) (h : ∀ i, offset i ≤ (π i).val) :
    ∑ i, jump π i = n^2 := by
  have h₀ : (∑ i, jump π i) + (∑ i : Fin (n+n), offset i) =
      ∑ i : Fin (n+n), i.val := by
    rw [← Equiv.sum_comp π (fun i => i.val),← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (h i))
  have hs : (∑ i : Fin (n+n), offset i) = 2 * ∑ j ∈ Finset.range n, j :=
    offset_sum n fun j => j
  rw [hs,Fin.sum_univ_eq_sum_range (fun i => i),Finset.sum_range_add,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_range,smul_eq_mul] at h₀
  rw [sq]
  omega

private theorem ramp {a b : ℕ} (h : a ≤ b) :
    2 * (∑ i ∈ Finset.range b, (a-i)) = a*(a+1) := by
  have he : (∑ i ∈ Finset.range b, (a-i)) = ∑ i ∈ Finset.range a, (a-i) :=
    (Finset.sum_subset (Finset.range_mono h) (fun i _ hi =>
      Nat.sub_eq_zero_of_le (not_lt.mp (mt Finset.mem_range.mpr hi)))).symm
  have hs : (∑ i ∈ Finset.range a, (a-i)) + (∑ i ∈ Finset.range a, i) = a*a := by
    rw [← Finset.sum_add_distrib]
    convert Finset.sum_congr (s₁ := Finset.range a) (s₂ := Finset.range a) rfl
      (fun i h => Nat.sub_add_cancel (Finset.mem_range.mp h).le) using 1
    simp
  rw [he]
  cases a with
  | zero => simp
  | succ j =>
    have hv := Finset.sum_range_id_mul_two (j+1)
    rw [Nat.add_sub_cancel] at hv
    linarith only [hs,hv]

def payment (D n : ℕ) := if D ≤ n then D^2 else n*D

theorem payment_pos {D : ℕ} (hD : 0 < D) (hn : 0 < n) : 0 < payment D n := by
  unfold payment
  split <;> positivity

theorem jump_lower (D : ℕ) (π : Equiv.Perm (Fin (n+n))) (h : ∀ i, offset i ≤ (π i).val) :
    payment D n ≤ ∑ i, (D-jump π i) := by
  unfold payment
  split
  · rename_i le
    have a : (∑ i, (2*D-(π i).val)) ≤
        (∑ i, (D-jump π i)) + (∑ i : Fin (n+n), (D-offset i)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      unfold jump
      specialize h i
      omega
    rw [Equiv.sum_comp π (fun i => 2*D-i.val),
      Fin.sum_univ_eq_sum_range (fun i => 2*D-i),
      offset_sum n (fun i => D-i),ramp le] at a
    have b := ramp (show 2*D ≤ n+n by omega)
    linarith only [a,b]
  · rename_i hD
    have a : (∑ _ : Fin (n+n), D) ≤ (∑ i, (D-jump π i)) + (∑ i, jump π i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun _ _ => by omega
    rw [jump_sum π h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at a
    linarith only [a,Nat.mul_le_mul_left n (le_of_not_ge hD)]

end ErdosWoods.Three.Bridge.Resultant
