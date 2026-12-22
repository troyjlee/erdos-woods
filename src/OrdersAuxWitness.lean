import OrdersAuxPredictor

/-! # Integral witnesses on copies of a tensor matrix -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Sweep.Tensor
open Real Finset NumberField
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
    {X R : Type} [Fintype X] [Fintype R] [LinearOrder R]
    {p : X → Finset X} {idx : X → ℕ} {d : X → ℝ}

variable {M : Matrix X X (𝓞 K)} {s t : X → ℕ} {q : Nat.Primes}

omit [NumberField K] in
theorem auxWitness (h : Witness q M p s t) :
    Witness q (auxMatrix (R:=R) M) (auxPast p)
      (fun j => s j.1) (fun i => t i.1) := by
  rintro ⟨i,r⟩ hi
  obtain ⟨c,d,hd,hq,hc,he⟩ := h i hi
  refine ⟨retain r c,d,hd,hq,retain_support hc r,?_⟩
  rintro ⟨y,k⟩ hy
  by_cases hk : r = k
  · subst k
    simpa [Fintype.sum_prod_type,retain,auxMatrix,Matrix.one_apply,ite_mul] using he y hy
  simp [Fintype.sum_prod_type,retain,auxMatrix,Matrix.one_apply,ite_mul,hk,Ne.symm hk]

#print axioms auxWitness
end ErdosWoods.Comparison.Orders.Tree.Sweep.Tensor
