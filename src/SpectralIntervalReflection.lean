import SpectralIntervalForm

/-!
# Both orders yield the same interval metric

Combining the two endpoint operators gives a triangular system with
diagonal entries b i − a j. Their nonvanishing gives uniqueness by
induction on i and reverse induction on j.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open Real Finset Matrix
open scoped Matrix
variable {D : Type} [LinearOrder D]

namespace Intervals
variable [Fintype D] (J : Intervals D) {i j : D} {s : Finset D}

open OrderDual

omit [Fintype D] in
theorem reflect_mass (i : D) : J.reflect.mass (toDual i) = J.mass i := by
  change -J.a i - -J.b i = J.b i - J.a i
  ring

theorem partition (f : D → ℝ) (i : D) :
    (∑ k ∈ before i, f k) + f i + (∑ k ∈ before (toDual i), f (ofDual k)) = ∑ k, f k := by
  have eq : (∑ k ∈ before (toDual i), f (ofDual k)) = ∑ k : D, if i < k then f k else 0 := by
    rw [before,sum_filter]
    refine Fintype.sum_equiv ofDual _ _ fun k => ?_
    rfl
  rw [eq,before,sum_filter,← show (∑ k, if i = k then f k else 0) = f i by simp,
    ← sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rcases lt_trichotomy k i with h|rfl|h
  · simp [h.ne',h,h.not_gt]
  · simp
  · simp [h.ne,h,h.not_gt]

theorem complementary (P : Matrix D D ℝ) (i j : D) :
    J.action P i j + J.reflect.action P (toDual i) (toDual j) =
      J.mass i * ∑ k, P k j := by
  erw [←partition (fun k => P k j) i,action,action,J.reflect_mass]
  change J.b i * P i j + J.mass i * (∑ k ∈ before i, P k j) +
    (-J.a i * P i j + J.mass i * (∑ k ∈ before (toDual i), P (ofDual k) j)) = _
  unfold mass
  ring

theorem column_mass (i : D) : ∑ j, J.form j i = J.mass i := by
  rw [←J.row_mass i]
  exact sum_congr rfl fun j _ => J.form_symm j i

theorem sylvester (i j : D) :
    J.action J.form i j + J.reflect.action J.form (toDual j) (toDual i) =
      J.mass i * J.mass j := by
  rw [J.adjoint i j,J.complementary,J.column_mass,mul_comm]

theorem reflected_eq (i j : D) :
    J.action J.reflect.form i j + J.reflect.action J.reflect.form (toDual j) (toDual i) =
      J.mass i * J.mass j := by
  erw [J.reflect.adjoint (toDual j) (toDual i),J.complementary]
  have h := J.reflect.column_mass (toDual j)
  rw [J.reflect_mass] at h
  exact congrArg (J.mass i * ·) h

theorem invariant (i j : D) : J.form i j = J.reflect.form (toDual i) (toDual j) := by
  induction i using (wellFounded_lt (α:=D)).induction generalizing j with
  | h i left =>
    induction j using (wellFounded_gt (α:=D)).induction with
    | h j right =>
      have h₁ := J.sylvester i j
      have h₂ := J.reflected_eq i j
      have e : ∑ k ∈ before i, J.form k j = ∑ k ∈ before i, J.reflect.form k j :=
        sum_congr rfl fun k h => left k (mem_before.mp h) _
      have f : ∑ k ∈ before (toDual j), J.form k i =
          ∑ k ∈ before (toDual j), J.reflect.form k i := by
        refine sum_congr rfl fun k h => ?_
        exact (J.form_symm (ofDual k) i).trans
          ((right (ofDual k) (mem_before (i:=k) (j:=toDual j) |>.mp h)).trans (J.reflect.form_symm (toDual i) k))
      simp only [action] at h₁ h₂
      erw [e,f,J.form_symm j i] at h₁
      erw [J.reflect.form_symm (toDual j) (toDual i)] at h₂
      apply mul_left_cancel₀ (sub_ne_zero.mpr (J.distinct i j))
      let b := J.mass i * ∑ k ∈ before i, J.reflect.form (toDual k) (toDual j)
      let c := J.mass j * ∑ k ∈ before (toDual j), J.reflect.form k (toDual i)
      erw [J.reflect_mass] at h₁ h₂
      change J.b i * J.form i j + b + (-J.a j * J.form i j + c) = _ at h₁
      change J.b i * J.reflect.form (toDual i) (toDual j) + b +
        (-J.a j * J.reflect.form (toDual i) (toDual j) + c) = _ at h₂
      linear_combination h₁ - h₂

#print axioms invariant
end Intervals
end ErdosWoods.Comparison.Orders.Cascade
