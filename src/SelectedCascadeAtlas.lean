import SelectedCascadePatchMoments
import SelectedCascadeTuning
/-! Locations of a disjoint union of gates in the full array. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Jacobi Jacobi.Trail Sensor Profile
namespace Carriers

variable {K X D J : Type} [Field K] {A : Env X} {N : ℕ}
  {P : Mux K A J D N} {Δ : Finset D}
  {I : Type} {Y : I → Type}


structure Atlas (P : Mux K A J D N) (Δ : Finset D) (Y : I → Type) where
  key : (Σ i, Y i) ≃ Hop Δ N
  timed : ∀ i x y, (Ledger.board P Δ).age (src (key ⟨i,x⟩)) =
    (Ledger.board P Δ).age (src (key ⟨i,y⟩))
  based : ∀ i x y, (Ledger.board P Δ).tag (src (key ⟨i,x⟩)) =
    (Ledger.board P Δ).tag (src (key ⟨i,y⟩))

namespace Atlas
variable (a : Atlas P Δ Y)

def sites (Y : I → Type) (Δ : Finset D) : I ⊕ Δ → Type
  | .inl i => Y i
  | .inr _ => Unit

instance [∀ i, Fintype (Y i)] (j : I ⊕ Δ) : Fintype (sites Y Δ j) := by
  cases j with
  | inl i => exact inferInstanceAs (Fintype (Y i))
  | inr => exact inferInstanceAs (Fintype Unit)

def locate : (Σ i, sites Y Δ i) → Point Δ N
  | ⟨.inl i,x⟩ => src (a.key ⟨i,x⟩)
  | ⟨.inr d,_⟩ => tip d


def location : (Σ i, sites Y Δ i) ≃ Point Δ N :=
  Equiv.ofBijective a.locate (by
    constructor
    · rintro ⟨i|i,x⟩ ⟨j|j,y⟩ h <;> simp only [locate] at h
      · have hinj : Function.Injective (src (D:=Δ) (N:=N)) := by
          rintro ⟨d,x⟩ ⟨e,y⟩
          simp [src]
        have hw : (⟨i,x⟩ : Sigma Y) = ⟨j,y⟩ := a.key.injective (hinj h)
        cases hw
        rfl
      · exact (src_ne_tip _ _ h).elim
      · exact (src_ne_tip _ _ h.symm).elim
      · have hh := congrArg Prod.fst h
        change i = j at hh
        subst j
        rw [show x = y from @Subsingleton.elim Unit _ x y]
    · exact tip_cases (fun d => ⟨⟨.inr d,()⟩,rfl⟩) fun p => by
        obtain ⟨⟨i,y⟩, rfl⟩ := a.key.surjective p
        exact ⟨⟨.inl i,y⟩,rfl⟩)

theorem same {Ω : Type} {f : Point Δ N → Ω}
    (h : ∀ i x y, f (src (a.key ⟨i,x⟩)) = f (src (a.key ⟨i,y⟩))) :
    ∀ i x y, f (a.location ⟨i,x⟩) = f (a.location ⟨i,y⟩) := by
  rintro (i|d) x y
  · exact h i x y
  rfl

#print axioms location
end Atlas
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
