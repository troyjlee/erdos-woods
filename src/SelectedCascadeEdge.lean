import SelectedCascadeLinks

/-!
# Wiring power sensors into common edge chains

A flagged column will be transmitted using successive products.
Unflagged columns retain their original variables.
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

abbrev Slots (N : ℕ) (F : S → Type) (s : S) := Fin (N+1) × F s

variable (act : S → Bool)
  (Q : ∀ s, Slots N F s → ℝ)
  (R : Rig A X (Slots N F))

def score (s : S) (t : Slots N F s) :=
  if act s then diff (fun j => Q s (j,t.2)) t.1 else Q s t

def forward [CommMonoid B] (z : Var X (Slots N F) → B) (s : S) (t : Slots N F s) :=
  if act s then chain (fun j => sig z s (j,t.2)) t.1 else sig z s t

def entry (s : S) (k : Fin (Nat.card X)) (x : X) :
    MvPolynomial (Var X (Slots N F)) A :=
  mark MvPolynomial.X s k * R.signal MvPolynomial.C (forward act MvPolynomial.X) s x ^ k.val

def trial : Rewire R.trial (Var X (Slots N F)) where
  entry := entry (S:=S) act R
  unit s := ⟨⟨0,Nat.card_pos⟩, fun x => by
    simp [entry,mark]⟩
  integral s k x := by
    unfold entry
    apply mul_mem
    · unfold mark
      split
      · exact one_mem _
      · exact intPoly_X _
    apply pow_mem
    exact sum_mem fun t _ =>
      mul_mem (by unfold forward;split
                  · exact prod_mem fun _ _ => intPoly_X _
                  · exact intPoly_X _)
        (intPoly_C (R.integral ..))

theorem trial_eval [Field B] (σ : A →+* B) (z : Var X (Slots N F) → B)
    (s : S) (k : Fin (Nat.card X)) (x : X) :
    MvPolynomial.eval₂Hom σ z ((trial act R).entry s k x) =
      mark z s k * R.signal σ (forward act z) s x ^ k.val := by
  change MvPolynomial.eval₂Hom σ z (entry act R s k x) = _
  unfold entry
  rw [map_mul,map_pow]
  congr 1
  · unfold mark
    split <;> simp
  by_cases h : act s <;> simp [Rig.signal,forward,sig,chain,h]

variable [Field B]

def splice (y : ∀ s, Slots N F s → B) (z : Var X (Slots N F) → B) :
    Var X (Slots N F) → B :=
  Sum.elim (fun p => y p.1 p.2) (fun a => z (.inr a))

theorem direct (f : S → ℕ → ℝ) (b : ℝ) :
    (trial act R).Lifts (PowerPrice.extend X (PowerPrice.wt Q b) f)
      (PowerPrice.extend X (PowerPrice.wt (score act Q) b) f) := by
  intro B _ p e z hz
  refine ⟨splice (forward act z) z,?_,?_⟩
  · rintro (⟨s,j,t⟩|k)
    · change p.av (forward act z s (j,t)) = exp (-(Q s (j,t) / b))
      by_cases h : act s
      · simp only [forward,h,ite_true]
        refine chain_value p (fun k => Q s (k,t)) _ ?_ j
        intro k
        simpa [PowerPrice.extend,PowerPrice.wt,sig,score,h] using hz (.inl ⟨s,k,t⟩)
      · simpa [PowerPrice.extend,PowerPrice.wt,sig,forward,score,h] using hz (.inl ⟨s,j,t⟩)
    · exact hz _
  intro s k x
  erw [R.trial_eval,trial_eval]
  rfl

end Beam.Links
end ErdosWoods.Comparison.Orders.Cascade
