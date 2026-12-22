import SpectralSigns
import SpectralOrderedRows

/-!
# Schur complement and endpoint orders of the sign blocks
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open Real Finset Matrix
open scoped Matrix
variable {D : Type} [LinearOrder D]

namespace Intervals
variable [Fintype D] (J : Intervals D) {i j : D} {s : Finset D}

open OrderDual OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
variable (u : Signs D) {band : D → Band}

theorem gram_split : (J.L u)ᵀ * J.L u + (J.H u)ᵀ * J.H u = J.G u := by
  ext i j
  rw [Matrix.add_apply,mul_apply,mul_apply,←sum_add_distrib,G,of_apply]
  by_cases he : u.neg i = u.neg j
  · rw [ite_eq_left he,←J.gram (!u.neg j) i j]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : u.neg k = u.neg j <;> simp [L,H,he,hk]
  rw [ite_eq_right he]
  refine sum_eq_zero fun k _ => ?_
  simp only [L,H,transpose_apply,of_apply]
  revert he
  cases u.neg i <;> cases u.neg j <;> cases u.neg k <;> simp

structure Compatible (u : Signs D) (band : D → Band) : Prop where
  neg : ∀ {i j}, i < j → u.neg i = true → u.neg j = true →
    (band i).lo < (band j).lo ∧ (band i).hi < (band j).hi
  pos : ∀ {i j}, i < j → u.neg i = false → u.neg j = false →
    (band j).lo < (band i).lo ∧ (band j).hi < (band i).hi

theorem ordered (h : Compatible u band) : OrderedRows (fun i => (band i).hi) (J.R u) where
  pos i := J.factor_diag _ _
  support i j hn := by
    have he : u.neg i = u.neg j := by_contra fun h => hn (J.R_zero u h)
    rcases lt_trichotomy i j with ht|ht|ht
    · right
      cases hj : u.neg j
      · rw [R,of_apply,hj] at hn
        exact (hn (J.reflect.T_upper (i:=toDual i) (j:=toDual j) ht)).elim
      · exact (h.neg ht (he.trans hj) hj).2
    · exact .inl ht
    · right
      cases hj : u.neg j
      · exact (h.pos ht hj (he.trans hj)).2
      · rw [R,of_apply,hj] at hn
        exact (hn (J.T_upper ht)).elim

theorem later (h : Compatible u band) (i j : D) (hn : J.L u i j ≠ 0) :
    i = j ∨ (band j).lo < (band i).lo := by
  rw [L,of_apply] at hn
  split at hn
  · rename_i he
    rcases lt_trichotomy i j with ht|ht|ht
    · cases hj : u.neg j
      · exact .inr (h.pos ht (he.trans hj) hj).1
      · rw [hj] at hn
        exact (hn (J.reflect.T_upper (i:=toDual i) (j:=toDual j) ht)).elim
    · exact .inl ht
    · cases hj : u.neg j
      · rw [hj] at hn
        exact (hn (J.T_upper ht)).elim
      · exact .inr (h.neg ht hj (he.trans hj)).1
  · contradiction

theorem schur (h : Compatible u band) :
    (J.L u)ᵀ * J.L u = J.G u - J.K u * ((J.R u)⁻¹ * ((J.R u)⁻¹)ᵀ) * J.K u := by
  have hr := (J.ordered u h).regular
  have he : ((J.R u)⁻¹)ᵀ * J.K u = -J.H u := by
    rw [←neg_neg (J.K u),←J.R_cross u,mul_neg,←Matrix.mul_assoc,←transpose_mul,
      mul_nonsing_inv _ hr,transpose_one,Matrix.one_mul]
  have hf := congrArg Matrix.transpose he
  rw [transpose_mul,transpose_transpose,J.K_symm,transpose_neg] at hf
  rw [←Matrix.mul_assoc,hf,Matrix.mul_assoc,he,neg_mul_neg]
  exact eq_sub_of_add_eq (J.gram_split u)

#print axioms schur
end Intervals
end ErdosWoods.Comparison.Orders.Cascade
