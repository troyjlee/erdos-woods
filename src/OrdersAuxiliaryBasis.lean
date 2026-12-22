import OrdersAuxActive

/-! # The actual ordered auxiliary tensor for the reverse sweep -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open Real Finset NumberField Module
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] {K : Type} [Field K] [NumberField K]
    {s : Shape} {k : ℕ} {M : Mesh ι} {A : Pattern K s k ι}
    {α : Type} [Fintype α] [DecidableEq α] {P : Nat.Primes}
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H B : ℝ}

variable {n c h : ℕ} {a : Fin n} {pick : Fin n → Fin c}
    {row : Fin n → α} {d : Fin c}


namespace Instructions
open Schedule OAI.NumberTheory.Transcendence.Arith Sweep.Bands
variable {q : ℕ} {δ : ℝ} {V : Palette q M A δ}
    (D : Config V symbol penalty H B n c) (p : Fin n)
    {R : Type} [Fintype R] [LinearOrder R] (r : R → α)


private theorem aux_before {X : Type} [Fintype X] (f : X → Finset X)
    (i : X × R) (r : R) (h : i.2 < r) :
    (i.1,r) ∈ Tensor.auxPast f i := mem_filter.mpr ⟨mem_univ _,Or.inr ⟨rfl,h⟩⟩

theorem auxiliary_basis (z : ℝ) (hr : ∀ i, penalty (r i) = 0) :
    Nonempty (D.AuxiliaryBasis p r z) := by
  exact ⟨{
    past := Tensor.auxPast (D.contextPast p)
    idx := Tensor.auxRank (D.contextIndex p)
    before := aux_before _
    pivots := D.previous_pivots p r
    order := Tensor.auxEarlier (D.context_earlier p)
    compatible := Tensor.auxOrder (D.context_higher p z)
    predicted := D.aux_predict p r hr
  }⟩

#print axioms auxiliary_basis
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
