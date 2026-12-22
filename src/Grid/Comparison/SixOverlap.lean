module

public import Grid.Comparison.SixSegments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite contacts in reciprocal coordinates

Combine two order functions at a fixed prime-power shift. The sweep
stops at the first impossible lower endpoint in the second column.
Its equivalence with the full double sum follows from ordering.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral
namespace Contacts
variable {s : Size} {I J : Segment} {q : ℕ}

/-- Length of the intersection of I and (1/q) J in the variable 1/z.
Input endpoints are stored on the z axis. -/
def overlap (q : ℕ) (I J : Segment) : ℚ :=
  let u := max I.A (q*J.A)
  let v := min I.B (q*J.B)
  if u < v then 20 / (u:ℚ) - 20 / (v:ℚ) else 0

def weighted (q : ℕ) (I J : Segment) : ℚ :=
  ((I.order*J.order:ℕ):ℚ) * overlap q I J

def sweep (q : ℕ) (I : Segment) : List Segment → ℚ
  | [] => 0
  | J::ys => if q*J.A < I.B then
      if I.A < q*J.B then weighted q I J + sweep q I ys else sweep q I ys
    else 0

def T (s : Size) (k l q : ℕ) : ℚ :=
  ((column s k).map (fun I => sweep q I (column s l))).sum

theorem outside (h : I.B ≤ q*J.A ∨ q*J.B ≤ I.A) : weighted q I J = 0 := by
  unfold weighted overlap
  simp only [ite_eq_right (show ¬max I.A (q*J.A) < min I.B (q*J.B) by omega),mul_zero]

theorem sweep_eq {ys : List Segment} (h : Ordered ys) (g : ∀ J ∈ ys, J.Good s) :
    sweep q I ys = (ys.map (weighted q I)).sum := by
  induction ys with
  | nil => rfl
  | cons J ys ih =>
    obtain ⟨pair,tail⟩ := List.pairwise_cons.mp h
    have hs := ih tail (fun K hk => g K (List.mem_cons_of_mem _ hk))
    rw [sweep,List.map_cons,List.sum_cons]
    split
    · split
      · rw [hs]
      rw [outside (Or.inr (by omega : q*J.B ≤ I.A)),zero_add,hs]
    have hb : I.B ≤ q*J.A := by omega
    rw [outside (Or.inl hb),zero_add]
    have small (K : Segment) (hK : K ∈ ys) : weighted q I K = 0 := by
      have hj := (g J (by simp)).2.1
      exact outside (Or.inl (hb.trans (Nat.mul_le_mul_left _ (hj.le.trans (pair K hK)))))
    rw [List.map_congr_left small]
    simp

theorem double_sum (s : Size) (k l q : ℕ) (hl : l = 1 ∨ l = 5) :
    T s k l q =
    ((column s k).map fun I => ((column s l).map (weighted q I)).sum).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  exact sweep_eq (column_check s hl).1 (column_check s hl).2

theorem overlap_eq (hi : I.Good s) (hj : J.Good s) (hq : 0 < q) :
    overlap q I J = max 0 (min I.r (J.r/q) - max I.l (J.l/q)) := by
  have ia : 0 < I.A := by have := hi.1; omega
  have ib := ia.trans hi.2.1
  have ja : 0 < J.A := by have := hj.1; omega
  have jb := ja.trans hj.2.1
  have qa := Nat.mul_pos hq ja
  have qb := Nat.mul_pos hq jb
  have aux (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
      20 / (max m n : ℕ) = min (20/(m:ℚ)) (20/n) ∧
      20 / (min m n : ℕ) = max (20/(m:ℚ)) (20/n) := by
    rcases le_total m n with h|h
    · have r := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 20)
        (by exact_mod_cast hm : (0:ℚ) < m) (by exact_mod_cast h : (m:ℚ) ≤ n)
      rw [max_eq_right h,min_eq_left h,min_eq_right r,max_eq_left r]
      exact ⟨rfl,rfl⟩
    have r := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 20)
      (by exact_mod_cast hn : (0:ℚ) < n) (by exact_mod_cast h : (n:ℚ) ≤ m)
    rw [max_eq_left h,min_eq_right h,min_eq_left r,max_eq_right r]
    exact ⟨rfl,rfl⟩
  have d (n : ℕ) : 20 / (n:ℚ) / q = 20 / ((q*n:ℕ):ℚ) := by
    simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
    ring
  unfold overlap Segment.r Segment.l
  rw [d J.A,d J.B,← (aux _ _ ia qa).1,← (aux _ _ ib qb).2]
  have lo : 0 < ((max I.A (q*J.A):ℕ):ℚ) := by positivity
  have hi' : 0 < ((min I.B (q*J.B):ℕ):ℚ) := by positivity
  dsimp only
  split
  · rename_i h
    exact (max_eq_right (sub_nonneg.mpr
      (div_le_div_of_nonneg_left (by norm_num) lo (by exact_mod_cast h.le)))).symm
  rename_i h
  exact (max_eq_left (sub_nonpos.mpr
    (div_le_div_of_nonneg_left (by norm_num) hi' (by exact_mod_cast le_of_not_gt h)))).symm

end Contacts
end ErdosWoods.Comparison.Four.Spectral
