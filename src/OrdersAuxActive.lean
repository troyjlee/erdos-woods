import OrdersAuxContext

/-! # Pivot witnesses from all previously active columns, followed by the blank copy -/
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


theorem aux_previous (a : Fin n) (ha : a ∈ active n p.val) (z : ι) (σ : Gal(K/ℚ)) :
    Tensor.Witness (V.clock.site none).resPrime (D.runMatrix p 1)
      (Tensor.auxPast (D.contextPast p))
      (fun i => Palette.multiplicity A symbol z σ (insertAt p r i a))
      (fun i => D.credit a z σ (routed p (Equiv.refl _) r i a)) := by
  have he := mem_active.mp ha
  let i : {l // l ≠ p} := ⟨a,fun h => (ne_of_lt he) (congrArg Fin.val h)⟩
  have hi (j : slices p α × R) : insertAt p r j a = j.1 i :=
    Tensor.peel_else (R:=fun _ => α) p (r j.2,j.1) i
  have hw : Tensor.Witness (V.clock.site none).resPrime (D.op p.val i) (D.pred p.val i)
      (Palette.multiplicity A symbol z σ) (D.credit a z σ) := by
    simp only [op,pred,show (i.val).val < p.val from he,ite_true]
    exact (D.face a).pivots z σ
  change Tensor.Witness _ _ _ _ (fun j => D.credit a z σ (insertAt p r j a))
  simp_rw [hi]
  exact Tensor.auxWitness (Tensor.lift_pivot
    (M:=fun l : {l // l ≠ p} => D.op p.val l)
    (fun l : {l // l ≠ p} => D.earlier p.val l) hw)

theorem previous_pivots :
    Pivots (V.clock.site none).resPrime (D.runMatrix p 1)
      (Tensor.auxPast (D.contextPast p))
      (D.previousDemand p V r) (D.auxDemand p (V:=V) (Equiv.refl _) r) := by
  intro y σ j hj
  rcases y with ⟨a,⟨b,z⟩|x⟩
  · have ha : a ∈ active n p.val := by by_contra hm; simp [auxDemand,demand,hm] at hj
    have hb : D.pick a = b := by by_contra hm; simp [auxDemand,demand,ha,hm] at hj
    simp only [previousDemand,auxDemand,demand,ha,hb,ite_true,Sum.elim_inl] at hj ⊢
    exact D.aux_previous p r a ha z σ j hj
  · refine ⟨0,1,one_ne_zero,?_,fun _ _ => rfl,?_⟩
    · simpa using (show (1:ℝ) < (V.clock.site none).resPrime.val by
        exact_mod_cast (V.clock.site none).resPrime.property.one_lt)
    · intro y h
      exact (lt_irrefl _ h).elim

#print axioms previous_pivots
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
