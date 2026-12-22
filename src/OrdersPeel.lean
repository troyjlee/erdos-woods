import OrdersGroupPrice
import OrdersTensorOracle

/-! # The tensor matrix on one selected coordinate and its complement -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Sweep.Tensor
open Real Finset NumberField
open scoped Classical BigOperators

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {R : Λ → Type}
    [∀ a, Fintype (R a)] {Y : Λ → Type} [∀ a, Fintype (Y a)]
    {K : Type} [Field K] [NumberField K]

abbrev outside (p : Λ) (R : Λ → Type) := ∀ a : {a // a ≠ p}, R a

def peel (p : Λ) (R : Λ → Type) : R p × outside p R ≃ (∀ a, R a) :=
  (Equiv.piSplitAt p R).symm

omit [Fintype Λ] [∀ a, Fintype (R a)] in
@[simp] theorem peel_here (p : Λ) (i : R p × outside p R) : peel p R i p = i.1 :=
  congrArg Prod.fst ((Equiv.piSplitAt p R).apply_symm_apply i)

omit [Fintype Λ] [∀ a, Fintype (R a)] in
@[simp] theorem peel_else (p : Λ) (i : R p × outside p R) (a : {a // a ≠ p}) :
    peel p R i a = i.2 a :=
  congrFun (congrArg Prod.snd ((Equiv.piSplitAt p R).apply_symm_apply i)) a

omit [Fintype Λ] [∀ a, Fintype (R a)] in
@[simp] theorem peel_symm_fst (p : Λ) (i : ∀ a, R a) :
    ((peel p R).symm i).1 = i p := rfl

variable {T : Type}

omit [∀ l, Fintype (R l)] [∀ l, Fintype (Y l)] in
theorem box_peel [CommSemiring T] (p : Λ) (M : ∀ a, Matrix (R a) (Y a) T)
    (i : R p × outside p R) (j : Y p × outside p Y) :
    box M (peel p R i) (peel p Y j) =
      M p i.1 j.1 * box (fun a : {a // a ≠ p} => M a) i.2 j.2 := by
  simp only [box,Matrix.of_apply]
  rw [Fintype.prod_eq_mul_prod_compl p,Finset.prod_subtype _ (p:=fun a => a ≠ p) (F:=inferInstance)
    (fun a => by simp)]
  simp only [peel_here,peel_else]

omit [∀ l, Fintype (R l)] in
theorem depth_peel [AddCommMonoid T] (p : Λ) (d : ∀ a, R a → T)
    (i : R p × outside p R) :
    depth d (peel p R i) =
      d p i.1 + depth (fun a : {a // a ≠ p} => d a) i.2 := by
  simp only [depth]
  rw [Fintype.sum_eq_add_sum_compl p,Finset.sum_subtype _ (p:=fun a => a ≠ p) (F:=inferInstance)
    (fun a => by simp)]
  simp only [peel_here,peel_else]

omit [NumberField K] [∀ l, Fintype (R l)] in
theorem box_split (p : Λ) [DecidableEq (R p)]
    (M : ∀ a, Matrix (R a) (R a) (𝓞 K)) (h : M p = 1) :
    Implementation.Split (peel p R) (peel p R) (box M)
      (fun _ => box (fun a : {a // a ≠ p} => M a)) := by
  constructor
  · exact fun z i j => by simp [box_peel,h]
  · exact fun z z' i j hz => by simp [box_peel,h,Ne.symm hz]

#print axioms box_split
end ErdosWoods.Comparison.Orders.Tree.Sweep.Tensor
