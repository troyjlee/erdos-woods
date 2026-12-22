import SelectedCascadeEdge

/-!
# Inverting the successive sensor variables
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Gauss PowerPrice

namespace Beam.Links
variable {N : ℕ} {S A B X : Type} [Field A]
    {F : S → Type} [Fintype S] [∀ s, Fintype (F s)] [Fintype X] [Nonempty X]

variable (act : S → Bool) (Q : ∀ s, Slots N F s → ℝ) (R : Rig A X (Slots N F))

def backward [Field B] (z : Var X (Slots N F) → B) (s : S) (t : Slots N F s) :=
  if act s then quotient (fun j => sig z s (j,t.2)) t.1 else sig z s t

omit [Fintype S] [∀ s, Fintype (F s)] [Fintype X] [Nonempty X] in
theorem restored [Field B] (z : Var X (Slots N F) → B) (hz : ∀ i, z i ≠ 0) :
    forward act (splice (backward act z) z) = sig z := by
  funext s t
  rcases t with ⟨j,t⟩
  by_cases h : act s
  · simp only [forward,sig,splice,backward,h,ite_true,Sum.elim_inl]
    exact chain_quotient (fun i => z (.inl ⟨s,i,t⟩)) (fun i => hz _) j
  · simp [forward,sig,splice,backward,h]

theorem inverse (f : S → ℕ → ℝ) (b : ℝ) :
    (trial act R).reverse.Lifts
      (PowerPrice.extend X (PowerPrice.wt (score act Q) b) f)
      (PowerPrice.extend X (PowerPrice.wt Q b) f) := by
  intro B _ p e z hz
  refine ⟨splice (backward act z) z,?_,?_⟩
  · rintro (⟨s,j,t⟩|k)
    · change p.av (backward act z s (j,t)) = exp (-(score act Q s (j,t) / b))
      by_cases h : act s
      · simp only [backward,score,h,ite_true]
        exact quotient_value p (fun k => Q s (k,t)) _ (fun k => hz (.inl ⟨s,k,t⟩)) j
      · simpa [PowerPrice.extend,PowerPrice.wt,sig,backward,score,h] using hz (.inl ⟨s,j,t⟩)
    · exact hz _
  intro s k x
  change MvPolynomial.eval₂Hom e _ ((trial act R).entry s k x) =
    MvPolynomial.eval₂Hom e _ (R.trial.coeff s k x)
  have hn (i) : z i ≠ 0 := by
    intro hi
    have hh := hz i
    rw [hi,map_zero] at hh
    exact (exp_pos _).ne hh
  erw [trial_eval,R.trial_eval,restored act z hn]
  rfl

def wire : Wire Q R where
  score := score act Q
  pull := trial act R
  direct _ f := direct act Q R f _
  inverse _ f := inverse act Q R f _

#print axioms wire
end Beam.Links
end ErdosWoods.Comparison.Orders.Cascade
