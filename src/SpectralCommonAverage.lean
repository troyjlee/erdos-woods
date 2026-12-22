import SpectralAdjustable

/-!
# One reduced-depth comparison for all candidates
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus Filter Finset
open scoped Classical
open Sweep (see)
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {Y : Type} [Fintype Y] [Nonempty Y] {B : Env Y} {T : Reading L B}
  {J : Type} [Fintype J] {P Q : ℝ → Reading L B}

namespace Adjustable

def vertex (i j : J) : ℝ := if i = j then 1 else 0

def fraction (J : Type) [Fintype J] := (Fintype.card J:ℝ)⁻¹

def combined (T : Reading L B) (R : J → ℝ → Reading L B) :=
  joinedList T R fun _ => fraction J

variable (R : J → ℝ → Reading L B)

theorem vertex_price (h : ∀ i, Adjustable T (R i)) (i : J) :
    joinedList T R (vertex i) = T ⊔ R i 1 := by
  apply le_antisymm
  · refine sup_le le_sup_left (Finset.sup_le fun j _ => ?_)
    by_cases hj : i = j
    · subst j
      simp [vertex]
    rw [vertex,ite_eq_right hj]
    exact (h j).floor.trans le_sup_left
  · refine sup_le le_sup_left (le_trans ?_ le_sup_right)
    exact le_trans (by simp [vertex] : R i 1 ≤ R i (vertex i i))
      (Finset.le_sup (f:=fun j => R j (vertex i j)) (mem_univ i))

variable [Nonempty J]

theorem average (h : ∀ i, Adjustable T (R i)) :
    (combined T R).cost ≤ fraction J • ∑ i, (T ⊔ R i 1).cost := by
  have hp : (0:ℝ) < Fintype.card J := by positivity
  have hs : (∑ _ : J, fraction J) = 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul,fraction,mul_inv_cancel₀ hp.ne']
  have hv (i : J) : vertex i ∈ Set.Icc (0:J → ℝ) 1 := by
    constructor <;> intro j <;> by_cases hi : i = j <;> simp [vertex,hi]
  have he : (∑ i, fraction J • vertex i) = (fun _ : J => fraction J) := by
    ext j
    simp [Finset.sum_apply,vertex]
  have e := (convex R h).map_sum_le
    (fun i _ => show 0 ≤ fraction J by unfold fraction; positivity)
    hs (fun i _ => hv i)
  simp only [vertex_price R h,he,←Finset.smul_sum] at e
  exact e

theorem joint_cost (h : ∀ i, Adjustable T (R i)) :
    (∑ _ : J, (combined T R).cost) ≤ ∑ i, (T ⊔ R i 1).cost := by
  have hp : (0:ℝ) < Fintype.card J := by positivity
  have e := smul_le_smul_of_nonneg_left (average R h) hp.le
  rw [smul_smul,fraction,mul_inv_cancel₀ hp.ne',one_smul] at e
  rw [sum_const,card_univ,←Nat.cast_smul_eq_nsmul ℝ]
  exact e

#print axioms joint_cost
end Adjustable

end ErdosWoods.Comparison.Orders.Tree.Polar
