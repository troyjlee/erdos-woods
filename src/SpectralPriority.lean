import SpectralIdeal

/-!
# Order the difference rows first, then the blocks in decreasing flag weight
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix
open Filtration (Column)
open ErdosWoods.Comparison.Orders.Symmetric (Rows upperRows)
open scoped Classical ComplexConjugate
variable (I : Type) [Fintype I] {β : Type} [Fintype β] [LinearOrder β]
  (N : β → ℕ)

def priority (a : Column N) : β ×ₗ ℕᵒᵈ := toLex (a.1,OrderDual.toDual a.2.val)

omit [Fintype β] [LinearOrder β] in
theorem priority_injective : Function.Injective (priority N) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  have e : (i,OrderDual.toDual j.val) = (k,OrderDual.toDual l.val) := congrArg ofLex h
  obtain rfl := (Prod.mk.inj e).1
  exact congrArg (Sigma.mk i) (Fin.ext (Prod.mk.inj e).2)

def key (a : I ⊕ Column N) : Fin (Fintype.card I) ⊕ₗ (β ×ₗ ℕᵒᵈ) :=
  toLex (Sum.map (Fintype.equivFin I) (priority N) a)

abbrev rowOrder : LinearOrder (I ⊕ Column N) :=
  LinearOrder.lift' (key I N) (by
    intro i j h
    have he := congrArg ofLex h
    exact (Sum.map_injective.mpr ⟨(Fintype.equivFin I).injective,priority_injective N⟩) he)

def predecessors : I ⊕ Column N → Finset (I ⊕ Column N) :=
  letI := rowOrder I N
  earlier

def prior (a : Column N) := univ.filter (fun b => priority N b < priority N a)

theorem mem_predecessors (a b : I ⊕ Column N) :
    a ∈ predecessors I N b ↔ key I N a < key I N b := by
  let := rowOrder I N
  exact mem_earlier

theorem after_all (a : Column N) : After (predecessors I N) (prior N) a := by
  constructor
  · intro i
    rw [mem_predecessors]
    exact Sum.Lex.inl_lt_inr _ _
  · intro i
    simp only [mem_predecessors,prior,mem_filter,mem_univ,true_and]
    exact Sum.Lex.inr_lt_inr_iff

theorem prior_iff (a b : Column N) :
    b ∈ prior N a ↔ b.1 < a.1 ∨ b.1 = a.1 ∧ a.2.val < b.2.val := by
  simp only [prior,mem_filter,mem_univ,true_and,priority,Prod.Lex.toLex_lt_toLex]
  rfl

theorem same_block (i : β) (k l : Rows (N i)) :
    (⟨i,k⟩ : Column N) ∈ prior N ⟨i,l⟩ ↔ k ∈ upperRows (N i) l := by
  simp [prior_iff,upperRows]

#print axioms after_all

end ErdosWoods.Comparison.Orders.Metric
