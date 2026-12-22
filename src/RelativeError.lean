import SelectedPrisms
import RelativeTwo

/-!
# Recovering the second reading from an integral input

Subtract the actual first coefficient in the dual numbers from the
approximate derivative of the residue. Multiplication by the other
factors of ξ converts this to a first coefficient in the parameter η.
It is integral on all inputs and gives the exact quotient on the kernel.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Relative
open NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open TrivSqZeroExt
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  (U : Descent.Dual P) (i : Slot p K)

def correction (x : P.R) : ℂ_[p] :=
  P.ev i (P.coeta i) * (P.D (P.ev i x) - snd (U.ev2 i x))

theorem ev_eta : P.ev i (P.eta i) = 0 := (P.ker i _).mpr dvd_rfl

theorem coeta_snd : P.ev i (P.coeta i) * snd (U.ev2 i (P.eta i)) = -1 := by
  have h := congrArg snd (U.dualEv_xi i)
  rw [← P.coeta_mul i,map_mul,DualNumber.snd_mul,U.fst_dualEv,U.fst_dualEv,ev_eta,
    mul_zero,add_zero] at h
  exact h

theorem on_kernel (x y : P.R) (h : x = P.eta i * y) :
    correction U i x = P.ev i y := by
  rw [correction,h,map_mul,ev_eta,zero_mul,P.D_zero,map_mul,DualNumber.snd_mul,
    U.fst_dualEv,U.fst_dualEv,ev_eta,zero_mul,zero_add,zero_sub,mul_neg,← mul_assoc,
    coeta_snd,neg_one_mul,neg_neg]

theorem integral_correction (x : P.R) : VBound p.val (correction U i x) 0 := by
  let t := P.teich i.1 (P.ev i x)
  have ht : U.ev2 i t = ⟨P.ev i x,P.D (P.ev i x)⟩ :=
    U.dualEv_teich i (P.norm_ev_le_one ..)
  have hv : P.ev i t = P.ev i x := by rw [← U.fst_dualEv i t,ht]; rfl
  obtain ⟨y,hy⟩ := (P.ker i (x-t)).mp (by rw [map_sub,hv,sub_self])
  have h := on_kernel U i _ _ hy
  rw [correction,map_sub,hv,sub_self,P.D_zero,map_sub,snd_sub,ht,zero_sub,neg_sub] at h
  change correction U i x = P.ev i y at h
  rw [h]
  exact input_bound P i y

theorem on_teich {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) :
    correction U i (P.teich i.1 x) = 0 := by
  rw [correction,← U.fst_dualEv i (P.teich i.1 x),U.dualEv_teich i hx]
  simp

theorem on_xi : correction U i (P.xi i.1) = P.ev i (P.coeta i) := by
  apply on_kernel
  rw [mul_comm,P.coeta_mul]

#print axioms integral_correction
end ErdosWoods.Comparison.Orders.Relative
