import SelectedCascadeTransport
/-! Integral evaluation of the sparse circuit. A phase pays for one deformation at each hop, and a root pays for two. -/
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

namespace Trail.Kit

variable {N : ℕ} {R W : Type} [CommRing R] [CommRing W]
  (k : Kit D N W) {f : W →+* R} (B : Board D)
  {v x y : Point D N → R} {δ : R} {U : Subring R}
  (hf : ∀ a, f a ∈ U) (hv : ∀ i, v i ∈ U) (hg : ∀ i, δ * v i ∈ U)
  (hx : ∀ i, x i ∈ U) (hy : ∀ i, y i ∈ U)

include hf hv

omit [Fintype D] in
private theorem pin (t : ℝ) e :
    (k.map f).mask B v t e ∈ U := by
  unfold mask
  split
  · exact U.mul_mem (hf _) (hv _)
  · exact U.zero_mem

include hx hy

private theorem return_mem {z : Point D N → R} (hz : ∀ i, z i ∈ U)
    (t : ℝ) (i : Point D N) :
    (k.map f).reflect B v x y z t i ∈ U := by
  refine U.sum_mem fun c _ => U.mul_mem (U.mul_mem (hf _) (pin k B hf hv _ _)) ?_
  refine U.sub_mem (U.sub_mem ?_ ?_) ?_
  · exact U.sum_mem fun j _ => U.mul_mem (hf _) (hy j)
  · exact U.sum_mem fun j _ => U.mul_mem (hf _) (hx j)
  · refine U.sum_mem fun e _ => U.mul_mem (U.mul_mem (hf _) (pin k B hf hv _ _)) ?_
    exact U.sum_mem fun j _ => U.mul_mem (hf _) (hz j)

include hg

private theorem path (i : Point D N) :
    (k.map f).signal B v δ x y i ∈ U := by
  have hu (a : W) (t : ℝ) e : δ * (f a * (k.map f).mask B v t e) ∈ U := by
    rw [mul_left_comm]
    refine U.mul_mem (hf _) ?_
    unfold mask wire
    split
    · rw [mul_left_comm]; exact U.mul_mem (hf _) (hg _)
    · rw [mul_zero]; exact U.zero_mem
  suffices ∀ n j, (k.map f).run B v δ x y n j ∈ U from this _ _
  intro n
  induction n with
  | zero => exact fun _ => U.zero_mem
  | succ n ih =>
    intro j
    rw [show (k.map f).run B v δ x y (n+1) = (k.map f).advance B v δ x y
      ((k.map f).run B v δ x y n) from Function.iterate_succ_apply' ..]
    refine U.add_mem (hx j) (U.add_mem (U.sum_mem fun e _ =>
      U.sum_mem fun l _ => U.mul_mem ?_ (ih l)) (U.sum_mem fun e _ =>
      U.mul_mem (hu _ _ _) (return_mem k B hf hv hx hy ih _ _)))
    unfold line
    split
    · exact hv _
    · rw [←mul_assoc]; exact U.mul_mem (hu _ _ _) (hf _)

theorem output_mem (hr : ∀ d, δ * (δ * v (root d)) ∈ U) (d : D) :
    (k.map f).output B v δ x y d ∈ U := by
  let z := (k.map f).signal B v δ x y
  have hz : ∀ i, z i ∈ U := path k B hf hv hg hx hy
  have ht {a : R} (ha : a ∈ U) (ha' : δ * a ∈ U) (e : D) :
      a * (k.map f).top δ d e ∈ U := by
    unfold top
    split
    · simpa using ha
    · rw [←mul_assoc,mul_comm a]
      exact U.mul_mem ha' (U.mul_mem (hf _) (hf _))
  rw [output,reading,mul_sum]
  refine U.sum_mem fun e _ => ?_
  rw [←mul_assoc,row,mul_add]
  refine U.add_mem (U.mul_mem (ht (hv _) (hg _) e) (hz _)) ?_
  rw [←mul_assoc,mul_comm _ δ,←mul_assoc]
  refine U.mul_mem (ht (hg _) (hr _) e) ?_
  refine U.sum_mem fun j _ => U.mul_mem (hf _) (U.add_mem ?_ ?_)
  · exact U.sum_mem fun l _ => U.mul_mem (hf _) (hz _)
  · exact U.sum_mem fun t _ => return_mem k B hf hv hx hy hz _ _

#print axioms output_mem
end Trail.Kit
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
