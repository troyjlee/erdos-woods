import SelectedCascadeSequential
/-! All polynomial operations commute with ring maps, including specialization. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open scoped Matrix.Norms.L2Operator
open Matrix
namespace Jacobi
variable {D : Type} [Fintype D]

namespace Trail
variable {N : ℕ}

variable {B : Board D} {R : Type} [CommRing R]

namespace Kit

variable {S : Type} [CommRing S] (k : Kit D N R) (f : R →+* S)

def map : Kit D N S where
  up := k.up.map f
  low := k.low.map f
  back := k.back.map f
  fore := k.fore.map f
  turn := k.turn.map f
  first := k.first.map f
  scale := f ∘ k.scale
  front := f ∘ k.front
  echo t := (k.echo t).map f
  all := k.all.map f

omit [Fintype D] in
theorem ordered_map (hk : k.Ordered B) : (k.map f).Ordered B where
  low i j h := hk.low i j fun he => h (by simp [map,he])
  top i j h := hk.top i j fun he => h (by simp [map,he])

variable (B : Board D) (v : Point D N → R)
  (δ : R) (x y z : Point D N → R)

omit [Fintype D] in
@[simp] theorem map_mask t e :
    f (k.mask B v t e) = (k.map f).mask B (f ∘ v) t e := by
  unfold mask
  split <;> simp [wire,map]

@[simp] theorem map_feed t e :
    f (k.feed B v x y z t e) = (k.map f).feed B (f ∘ v) (f ∘ x) (f ∘ y) (f ∘ z) t e := by
  simp only [feed,mulVec,dotProduct,map_sub,map_sum,map_mul,map_mask]
  simp [map]

@[simp] theorem map_reflect t i :
    f (k.reflect B v x y z t i) = (k.map f).reflect B (f ∘ v) (f ∘ x) (f ∘ y)
      (f ∘ z) t i := by
  simp only [reflect,map_sum,map_mul,map_mask,map_feed]
  rfl

omit [Fintype D] in
@[simp] theorem map_line i e j :
    f (k.line B v δ i e j) = (k.map f).line B (f ∘ v) (f δ) i e j := by
  unfold line
  split
  · rfl
  simp only [map_mul,map_mask]; rfl

@[simp] theorem map_advance i :
    f (k.advance B v δ x y z i) =
      (k.map f).advance B (f ∘ v) (f δ) (f ∘ x) (f ∘ y) (f ∘ z) i := by
  simp only [advance,map_add,map_sum,map_mul,map_mask,map_line,map_reflect]
  rfl

theorem map_signal :
    f ∘ k.signal B v δ x y = (k.map f).signal B (f ∘ v) (f δ) (f ∘ x) (f ∘ y) := by
  suffices ∀ n, f ∘ k.run B v δ x y n =
      (k.map f).run B (f ∘ v) (f δ) (f ∘ x) (f ∘ y) n from this _
  intro n
  induction n with
  | zero => funext i; simp [run]
  | succ n ih =>
    rw [run,Function.iterate_succ_apply',run,Function.iterate_succ_apply']
    funext i
    rw [Function.comp_apply,map_advance]
    exact congrArg (fun z => (k.map f).advance B (f ∘ v) (f δ) (f ∘ x) (f ∘ y) z i) ih

@[simp] theorem map_plus d :
    f (k.plus B v x y z d) = (k.map f).plus B (f ∘ v) (f ∘ x) (f ∘ y) (f ∘ z) d := by
  simp only [plus,map_add,map_sum,map_mul,map_reflect]
  rfl

@[simp] theorem map_reading d :
    f (k.reading B v δ x y z d) = (k.map f).reading B (f ∘ v) (f δ) (f ∘ x)
      (f ∘ y) (f ∘ z) d := by
  have ht e : f (k.top δ d e) = (k.map f).top (f δ) d e := by
    unfold top
    split
    · exact map_one _
    simp [map]
  simp only [reading,row,mulVec,dotProduct,map_add,map_mul,map_sum,map_plus,ht]
  rfl

theorem map_output d :
    f (k.output B v δ x y d) = (k.map f).output B (f ∘ v) (f δ) (f ∘ x) (f ∘ y) d := by
  rw [output,map_reading,map_signal]
  rfl

omit [Fintype D] in
theorem map_hessian d e :
    f (k.hessian v δ d e) = (k.map f).hessian (f ∘ v) (f δ) d e := by
  simp [hessian,map]

#print axioms map_output
end Kit
end Trail
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
