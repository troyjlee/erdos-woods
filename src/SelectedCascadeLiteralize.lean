import SelectedCascadeLinks
import SelectedCascadeTransport
/-! Switching off the correction recovers each entire unmodified column. -/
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

variable {k : Kit D N R} (B : Board D) (v x y : Point D N → R)

omit [Fintype D] in
@[simp] theorem src_eq (e f : Hop D N) : src e = src f ↔ e = f := by
  obtain ⟨_,_⟩ := e
  obtain ⟨_,_⟩ := f
  simp [src,Fin.castSucc_inj]

theorem tip_zero (hk : k.Ordered B) (d : D) :
    k.signal B v 0 x y (tip d) = x (tip d) := by
  rw [fixed hk]
  simp [advance,line,(src_ne_tip _ _).symm]

theorem at_zero (hk : k.Ordered B) (e : Hop D N) :
    k.signal B v 0 x y (src e) =
      x (src e) + v (dst e) * k.signal B v 0 x y (dst e) := by
  conv_lhs => rw [fixed hk]
  simp only [advance,zero_mul,sum_const_zero,add_zero]
  rw [sum_eq_single e]
  · simp [line,ite_mul]
  · intro f _ hf
    simp [line,hf.symm]
  exact fun h => (h (mem_univ e)).elim

open Beam.Links

theorem original (hk : k.Ordered B) (d : D) :
    k.output B v 0 x y d =
      ∑ j, chain (fun i => v (d,i)) j * x (d,j) := by
  let u := k.signal B v 0 x y
  let z := chain (fun i => v (d,i))
  have h : ∑ j, z j * u (d,j) =
      (∑ j, z j * x (d,j)) + ∑ i : Fin N, z i.succ * u (d,i.succ) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (fun j => z j * x (d,j))]
    rw [add_right_comm,←sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      have he : u (d,i.castSucc) = x (d,i.castSucc) + v (d,i.succ) * u (d,i.succ) :=
        at_zero B v x y hk (d,i)
      rw [he,mul_add,←mul_assoc]
      simp [z,chain_step]
    exact congrArg (_ * ·) (tip_zero B v x y hk d)
  rw [Fin.sum_univ_succ] at h
  rw [← add_right_cancel h]
  change k.output B v 0 x y d = chain _ _ * _
  rw [chain_zero]
  simp [output,reading,row,top,ite_mul,root,u]

omit [Fintype D] in
theorem hessian_zero (k : Kit D N R) : k.hessian v 0 = 0 := by
  ext i j
  simp [hessian]

#print axioms original
end Kit
end Trail
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
