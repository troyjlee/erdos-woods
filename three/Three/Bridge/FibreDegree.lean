import Three.Bridge.Fibres

/-! # Degrees of the seven individual parameter lines -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace ErdosWoods.Three.Bridge.Fibre
open MvPolynomial Simultaneous Threshold Ambient
open Compact (Slot Row)

private def active (i j : Fin 7) : ℕ := if j = i then 1 else 0
private def dc (i : Fin 7) (j : Slot) := 6*active i 5 + active i (Fin.castAdd 2 j)
private def cost (w : Slot → ℕ) (i : Fin 7) := ∑ j ∈ tail, w j * dc i j

private def price (w : Slot → ℕ) (i : Fin 7) : Axis → ℕ
  | .x j => if j = 0 then active i 0 + max (2*(cost w i + active i 0)) (110*active i 5)
      else dc i j
  | .s => active i 5
  | .y => cost w i + active i 0
  | .T => cost (fun j => w j-1) i + active i 6
  | .V => 6*active i 5 + active i 6
  | .W => cost (fun j => w j-1) i

private theorem numeric : ∀ k i a, price (Compact.weight k) i a ≤ axisDegree i ∧
    (6 ≤ i.val → 1 < depth a → price (Compact.weight k) i a = 0) := by
  decide +kernel

def slice (z : Params) (i j : Fin 7) : MvPolynomial (Fin 1) ℤ :=
  if j = i then X 0 else C (z j)

variable (z : Params) (i : Fin 7)

private theorem degree (j : Fin 7) :
    (slice z i j).totalDegree ≤ active i j := by
  unfold slice active
  split <;> simp only [totalDegree_X,totalDegree_C,le_refl]

private theorem s_cost : (S₀ (slice z i)).totalDegree ≤ active i 5 := by
  refine (totalDegree_add _ _).trans (max_le ?_ (degree z i 5))
  simp

private theorem sixth_cost : (S₀ (slice z i)^6).totalDegree ≤ 6*active i 5 := by
  refine (totalDegree_pow _ _).trans ?_
  simpa [mul_comm] using Nat.mul_le_mul_left 6 (s_cost z i)

private theorem base_cost (j : Slot) :
    (base (slice z i) j).totalDegree ≤ dc i j := by
  refine (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans ?_))
  exact Nat.add_le_add (sixth_cost z i) (degree z i _)

private theorem b_cost (w : Slot → ℕ) :
    (B w (slice z i)).totalDegree ≤ cost w i := by
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (totalDegree_pow _ _).trans ?_
  simpa [mul_comm] using Nat.mul_le_mul_left (w j) (base_cost z i j)

private theorem y_cost (w : Slot → ℕ) :
    (Y w (slice z i)).totalDegree ≤ cost w i + active i 0 :=
  (totalDegree_mul _ _).trans (Nat.add_le_add (b_cost z i w) (degree z i _))

private theorem offset_cost (l : List Slot) :
    (offset (slice z i) l).totalDegree ≤ (l.map (dc i)).sum + active i 6 := by
  induction l with
  | nil => simpa [offset] using degree z i 6
  | cons j l ih =>
    rw [offset,List.map_cons,List.sum_cons,add_assoc]
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans
      (Nat.add_le_add (base_cost z i _) ih)) ?_)
    exact (degree z i _).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

private theorem site_cost (w : Slot → ℕ) (hw : w 0 = 1) (a : Axis) :
    (site w (slice z i) a).totalDegree ≤ price w i a := by
  let u := slice z i
  cases a with
  | x j =>
    change (coord w u j).totalDegree ≤ _
    by_cases hj : j = 0
    · simp only [price,coord,hj,↓reduceIte]
      refine (totalDegree_mul _ _).trans (Nat.add_le_add (degree z i _) ?_)
      refine (totalDegree_sub _ _).trans (max_le
        ((totalDegree_pow _ _).trans (le_max_of_le_left ?_))
        ((totalDegree_pow _ _).trans (le_max_of_le_right ?_)))
      · simpa [mul_comm] using Nat.mul_le_mul_left 2 (y_cost z i w)
      · simpa [mul_comm] using Nat.mul_le_mul_left 110 (s_cost z i)
    simpa only [price,coord,hj,↓reduceIte] using base_cost z i j
  | s => exact s_cost z i
  | y => exact y_cost z i w
  | T =>
    change (offset u (factors w)).totalDegree ≤ _
    have h := offset_cost z i (factors w)
    rw [factors_sum] at h
    simpa only [price,cost,smul_eq_mul] using h
  | V =>
    change (V u).totalDegree ≤ _
    refine (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans ?_))
    exact Nat.add_le_add (sixth_cost z i) (degree z i _)
  | W =>
    change (Compact.monomial (fun i => w i-1) (coord w u)).totalDegree ≤ _
    rw [power w hw]
    exact b_cost z i (fun j => w j - 1)

theorem line_cost (k : Row) (a : Axis) :
    (site (Compact.weight k) (slice z i) a).totalDegree ≤ axisDegree i :=
  (site_cost z i _ (Compact.valid k).1 a).trans (numeric k i a).1

theorem line_constant (k : Row) (hi : 6 ≤ i.val) (a : Axis) (ha : 1 < depth a) :
    ∃ c, site (Compact.weight k) (slice z i) a = C c := by
  have h := site_cost z i _ (Compact.valid k).1 a
  rw [(numeric k i a).2 hi ha] at h
  exact ⟨_,totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)⟩

end ErdosWoods.Three.Bridge.Fibre
