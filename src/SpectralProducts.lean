import SpectralField

/-!
# The entire determinant product over the finite filtration
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration.Clip
open Finset Matrix
open ErdosWoods.Comparison.Orders.Symmetric (Rows J q rank)
open scoped Classical
variable {X G I : Type} {m h k d n : ℕ}
variable {Y : Type} {K Z : ℕ} {S : Schedule X G I m}
  {P : Extension X Y (Rows (2*m)) K d Z} {c : X → X → ℝ}
variable {E : Type} [Field E] {W : Set (AbsoluteValue E ℝ)} {a : ℝ}
open ErdosWoods.Comparison.Orders.Symmetric (Tuning Pairing Block rho pivotSq arch rowBound)
variable [CharZero E]

namespace BasisData
variable (B : BasisData E I (2*m)) (S : Schedule X G I m)
  (F : Recipe (blank E X) (S.stage B.frames m m))

def multiplier (x : X) : E :=
  ∏ i, (B.T (S.tag x)).restore i i ^ S.list m m x i

theorem multiplier_ne (x : X) : B.multiplier S x ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ((B.T _).diagonal_ne (B.regular _) i)

def layers (x : X) (H : ℕ) : E :=
  ∏ j ∈ range H, ((B.fields S F x).layer (j+1) j.succ_pos).C.det

theorem layers_ne (x : X) (H : ℕ) : B.layers S F x H ≠ 0 :=
  prod_ne_zero_iff.mpr fun j _ => ((B.fields S F x).layer (j+1) j.succ_pos).ne

omit [CharZero E] in
theorem repeats {ι : Type} [Fintype ι] (f : ι → E) (u : ι → ℕ) (H : ℕ)
    (hu : ∀ i, u i ≤ H) :
    (∏ j ∈ range H, ∏ i : Active u (j+1), f i.val) = ∏ i, f i ^ u i := by
  have he (j : ℕ) :
      (∏ i : Active u (j+1), f i.val) = ∏ i, if j < u i then f i else 1 := by
    rw [← prod_subtype (univ.filter (fun i => j+1 ≤ u i)) (by simp : ∀ i,
      i ∈ univ.filter (fun i => j+1 ≤ u i) ↔ j+1 ≤ u i),prod_filter]
    rfl
  simp_rw [he]
  rw [prod_comm]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_filter,show (range H).filter (fun j => j < u i) = range (u i) by
    ext j
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp fun h => h.trans_le (hu i)]
  simp

theorem layers_sq (x : X) (H : ℕ) (hu : ∀ i, S.list m m x i ≤ H) :
    B.layers S F x H ^ 2 = B.multiplier S x ^ 2 := by
  rw [layers,← prod_pow]
  simp_rw [determinant]
  rw [prod_pow]
  exact congrArg (fun z : E => z^2)
    (repeats (fun i => (B.T (S.tag x)).restore i i) _ H hu)

theorem arch_bound (x : X) (σ : E →+* ℂ) :
    Real.log ‖σ (B.multiplier S x)‖ ≤
    ∑ i, (S.list m m x i:ℝ) *
      (Real.log (Real.sqrt (pivotSq (2*m) ((B.A (S.tag x)).map σ) i)) + 1) := by
  rw [multiplier,map_prod,norm_prod,Real.log_prod]
  · refine sum_le_sum fun i _ => ?_
    rw [map_pow,norm_pow,Real.log_pow]
    exact mul_le_mul_of_nonneg_left ((B.T _).log_control σ (B.regular _) i)
      (Nat.cast_nonneg _)
  · intro i _
    exact norm_ne_zero_iff.mpr ((map_ne_zero_iff _ σ.injective).mpr
      (pow_ne_zero _ ((B.T _).diagonal_ne (B.regular _) i)))

#print axioms layers_sq
#print axioms arch_bound
end BasisData
end ErdosWoods.Comparison.Orders.Filtration.Clip
