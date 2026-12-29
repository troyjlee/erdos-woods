import Three.Bridge.Fibres

/-! # Degrees of the six individual parameter lines -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace ErdosWoods.Three.Bridge.Fibre
open MvPolynomial Simultaneous Threshold Ambient
open Grouped (Slot Row)

private def active (i j : Fin 6) : ℕ := if j = i then 1 else 0
private def dc (i : Fin 6) (j : Slot) := active i 4 + active i (idx j)
private def activeBase (i : Fin 6) := if i = 5 ∨ i = 0 then 0 else 1
private def cost (w : Slot → ℕ) (i : Fin 6) := ∑ j, w j * dc i j

private def xp (w : Slot → ℕ) (i : Fin 6) : Slot → ℕ :=
  ![active i 0 + max (2*(cost (bp w) i + active i 0)) (86*active i 4),dc i 0 + dc i 2,dc i 1]

private def zp (w : Slot → ℕ) (i : Fin 6) : Slot → ℕ :=
  let x := xp w i
  ![dc i 2 + (x 1 + x 2),dc i 2 + (x 0 + x 2),dc i 2 + (x 0 + x 1)]

private def price (w : Slot → ℕ) (i : Fin 6) : Axis → ℕ
  | .x j => xp w i j
  | .z j => zp w i j
  | .s => active i 4
  | .y => cost (bp w) i + active i 0
  | .T => cost (wp w) i + 9*activeBase i + active i 5
  | .V => 9*activeBase i + 10*active i 4 + active i 5
  | .W => cost (wp w) i

private theorem numeric : ∀ k i a, price (Grouped.weight k) i a ≤ axisDegree i ∧
    (5 ≤ i.val → 1 < depth a → price (Grouped.weight k) i a = 0) := by
  decide +kernel

def slice (z : Params) (i j : Fin 6) : MvPolynomial (Fin 1) ℤ :=
  if j = i then X 0 else C (z j)

variable (z : Params) (i : Fin 6)

private theorem degree (j : Fin 6) :
    (slice z i j).totalDegree ≤ active i j := by
  unfold slice active
  split <;> simp only [totalDegree_X,totalDegree_C,le_refl]

private theorem s_cost : (S₀ (slice z i)).totalDegree ≤ active i 4 := by
  refine (totalDegree_add _ _).trans (max_le ?_ (degree z i 4))
  simp

private theorem tenth_cost : (S₀ (slice z i)^10).totalDegree ≤ 10*active i 4 := by
  refine (totalDegree_pow _ _).trans ?_
  simpa [mul_comm] using Nat.mul_le_mul_left 10 (s_cost z i)

private theorem base_cost (j : Slot) :
    (base (slice z i) j).totalDegree ≤ dc i j := by
  refine (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans ?_))
  exact Nat.add_le_add (s_cost z i) (degree z i _)

private theorem product_cost (w : Slot → ℕ) :
    (Grouped.monomial w (base (slice z i))).totalDegree ≤ cost w i := by
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (totalDegree_pow _ _).trans ?_
  simpa [mul_comm] using Nat.mul_le_mul_left (w j) (base_cost z i j)

private theorem y_cost (w : Slot → ℕ) :
    (Y w (slice z i)).totalDegree ≤ cost (bp w) i + active i 0 :=
  (totalDegree_mul _ _).trans (Nat.add_le_add (product_cost z i (bp w)) (degree z i _))

private theorem base_ok : ∀ i j, dc i j ≤ activeBase i := by decide +kernel

private theorem jet_cost (n : ℕ) (l : List Slot) :
    (jet (S₀ (slice z i)) (trim (slice z i)) n l).totalDegree ≤ n * activeBase i := by
  induction n generalizing l with
  | zero => simp [jet]
  | succ n ih =>
    induction l with
    | nil => simp [jet]
    | cons j l t =>
      rw [jet,trim_apply]
      refine (totalDegree_sub _ _).trans (max_le t ((totalDegree_mul _ _).trans ?_))
      rw [Nat.succ_mul,add_comm (n * activeBase i)]
      exact Nat.add_le_add ((totalDegree_mul _ _).trans
        ((Nat.add_le_add (s_cost z i) (degree z i _)).trans (base_ok i j))) (ih _)

private theorem offset_cost (n : ℕ) (l : List Slot) :
    (offset (slice z i) n l).totalDegree ≤ (l.map (dc i)).sum + n * activeBase i := by
  have up (j : Slot) : active i (idx j) ≤ dc i j := Nat.le_add_left ..
  induction n generalizing l with
  | zero =>
    induction l with
    | nil => simp [offset]
    | cons j l ih =>
      rw [offset,List.map_cons,List.sum_cons,add_assoc]
      refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans
        (Nat.add_le_add (base_cost z i _) ih)) ?_)
      exact (degree z i _).trans ((up j).trans (Nat.le_add_right _ _))
  | succ n ih =>
    induction l with
    | nil => simp [offset]
    | cons j l t =>
      rw [offset]
      refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_)
        ((totalDegree_mul _ _).trans ?_))
      · rw [List.map_cons,List.sum_cons,add_assoc]
        exact Nat.add_le_add (base_cost z i _) t
      rw [Nat.succ_mul, ← add_assoc,add_comm (_ + n * activeBase i)]
      exact Nat.add_le_add ((degree z i _).trans ((up j).trans (base_ok i j))) (ih _)

private theorem x_cost (w : Slot → ℕ) (j : Slot) :
    (coord w (slice z i) j).totalDegree ≤ xp w i j := by
  fin_cases j
  · change (X₀ w (slice z i)).totalDegree ≤
      active i 0 + max (2*(cost (bp w) i + active i 0)) (86*active i 4)
    refine (totalDegree_mul _ _).trans (Nat.add_le_add (degree z i _) ?_)
    refine (totalDegree_sub _ _).trans (max_le
      ((totalDegree_pow _ _).trans (le_max_of_le_left ?_))
      ((totalDegree_pow _ _).trans (le_max_of_le_right ?_)))
    · simpa [mul_comm] using Nat.mul_le_mul_left 2 (y_cost z i w)
    · simpa [mul_comm] using Nat.mul_le_mul_left 86 (s_cost z i)
  · exact (totalDegree_mul _ _).trans
      (Nat.add_le_add (base_cost z i 0) (base_cost z i 2))
  exact base_cost z i 1

private theorem site_cost (w : Slot → ℕ) (a : Axis) :
    (site w (slice z i) a).totalDegree ≤ price w i a := by
  let u := slice z i
  cases a with
  | x j => exact x_cost z i w j
  | z j =>
    have aux (j k : Slot) : (base u 2 * (coord w u j * coord w u k)).totalDegree ≤
        dc i 2 + (xp w i j + xp w i k) :=
      (totalDegree_mul _ _).trans (Nat.add_le_add (base_cost z i 2)
        ((totalDegree_mul _ _).trans (Nat.add_le_add (x_cost z i w j) (x_cost z i w k))))
    fin_cases j
    · exact aux 1 2
    · exact aux 0 2
    exact aux 0 1
  | s => exact s_cost z i
  | y => exact y_cost z i w
  | T =>
    change (offset u 9 (factors (wp w)) - W w u * u 5).totalDegree ≤ _
    have h := offset_cost z i 9 (factors (wp w))
    rw [factors_sum] at h
    refine (totalDegree_sub _ _).trans (max_le ?_ ((totalDegree_mul _ _).trans ?_))
    · simp only [price,cost,smul_eq_mul] at *
      exact h.trans (Nat.le_add_right ..)
    exact Nat.add_le_add ((product_cost z i _).trans (Nat.le_add_right ..)) (degree z i _)
  | V =>
    change (V w u).totalDegree ≤ _
    refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_mul _ _).trans ?_))
    · exact (jet_cost z i _ _).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
    exact Nat.add_le_add ((tenth_cost z i).trans (Nat.le_add_left ..)) (degree z i _)
  | W => exact product_cost z i (wp w)

theorem line_cost (k : Row) (a : Axis) :
    (site (Grouped.weight k) (slice z i) a).totalDegree ≤ axisDegree i :=
  (site_cost z i (Grouped.weight k) a).trans (numeric k i a).1

theorem line_constant (k : Row) (hi : 5 ≤ i.val) (a : Axis) (ha : 1 < depth a) :
    ∃ c, site (Grouped.weight k) (slice z i) a = C c := by
  have h := site_cost z i (Grouped.weight k) a
  rw [(numeric k i a).2 hi ha] at h
  exact ⟨_,totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)⟩

/-- T and V are the only coordinates that could need degree above 9
on the first base line. W itself has degree at most three. -/
theorem first_cost (k : Row) (a : Axis) (ha : a ≠ .T) (hb : a ≠ .V) :
    (site (Grouped.weight k) (slice z 1) a).totalDegree ≤ 9 := by
  have h : ∀ l b, b ≠ Axis.T → b ≠ Axis.V → price (Grouped.weight l) 1 b ≤ 9 := by
    decide +kernel
  exact (site_cost z 1 _ a).trans (h k a ha hb)

end ErdosWoods.Three.Bridge.Fibre
