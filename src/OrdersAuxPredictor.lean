import OrdersAuxOrder

/-! # Projected orthogonal comparisons with identical blank copies -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Sweep.Tensor
open Real Finset NumberField
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
    {X R : Type} [Fintype X] [Fintype R] [LinearOrder R]
    {p : X → Finset X} {idx : X → ℕ} {d : X → ℝ}

variable {M : Matrix X X (𝓞 K)} {w : X → ℝ} {D : X → Emb K → ℝ}

def retain {A : Type} [Zero A] (r : R) (c : X → A) (j : X × R) :=
  if j.2 = r then c j.1 else 0

theorem retain_support {A : Type} [Zero A] {c : X → A} {i : X}
    (hc : ∀ j, j ∉ p i → c j = 0) (r : R) (j : X × R)
    (hj : j ∉ auxPast p (i,r)) : retain r c j = 0 := by
  rw [retain]
  split
  · exact hc _ fun h => hj (mem_filter.mpr ⟨mem_univ _,Or.inl ⟨by assumption,h⟩⟩)
  · rfl

omit [NumberField K] in
theorem auxPredicted (h : Predicted M p w D) :
    Predicted (auxMatrix (R:=R) M) (auxPast p)
      (fun j => w j.1) (fun i => D i.1) := by
  rintro ⟨i,r⟩ σ
  obtain ⟨c,hc,hs⟩ := h i σ
  refine ⟨retain r c,retain_support hc r,le_trans ?_ hs⟩
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun a _ => ?_
  rw [sum_eq_single r]
  · simp [Fintype.sum_prod_type,retain,auxMatrix,Matrix.one_apply,ite_mul]
  · intro b _ hb
    simp [Fintype.sum_prod_type,retain,auxMatrix,Matrix.one_apply,ite_mul,Ne.symm hb]
  · simp

#print axioms auxPredicted
end ErdosWoods.Comparison.Orders.Tree.Sweep.Tensor
