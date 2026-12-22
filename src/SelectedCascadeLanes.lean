import SelectedCascadePackedTest
/-! The marked lanes of a rectangular dilation grid. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Sensor Mux Jacobi Jacobi.Trail Carriers Ledger Profile
namespace Pack

variable {K X E J : Type} [Field K] [NumberField K]
  {A : Env X} (B : J → Block K A) (Q : Mux K A Unit E 1) {κ : ℝ} (hk : 0 < κ)


abbrev Page (B : J → Block K A) (E : Type) (n : ℕ) := WindowProtocol (Index B E) n
abbrev Lane (B : J → Block K A) (E : Type) (n : ℕ) := Σ i : Index B E, Fiber n i

abbrev Main (B : J → Block K A) (E : Type) (n : ℕ) :=
  Σ i : Rows B, Fiber n (.inl i : Index B E)

abbrev Rest (B : J → Block K A) (E : Type) (n : ℕ) :=
  Σ i : E, Fiber n (.inr i : Index B E)

variable [Fintype E] [Fintype J]
def active (B : J → Block K A) (E : Type) [Fintype E] (n : ℕ) : Finset (Lane B E n) :=
  univ.filter (fun F => F.1.isLeft)

variable {B} {n : ℕ}

def named (F : Main B E n) : active B E n :=
  ⟨⟨.inl F.1,F.2⟩,by simp [active]⟩

def aside (F : Rest B E n) : ↥((active B E n)ᶜ) :=
  ⟨⟨.inr F.1,F.2⟩,by simp [active]⟩

omit [NumberField K] in
theorem named_inj : Function.Injective (named (B:=B) (E:=E) (n:=n)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  replace he := congrArg Subtype.val he
  change (⟨.inl i,x⟩ : Lane B E n) = ⟨.inl j,y⟩ at he
  rw [Sigma.mk.injEq,Sum.inl.injEq] at he
  cases he.1
  exact congrArg _ (eq_of_heq he.2)

def includeMain : Main B E n ≃ active B E n :=
  Equiv.ofBijective named ⟨named_inj,by
    rintro ⟨⟨i|i,f⟩,h⟩
    · exact ⟨⟨i,f⟩,rfl⟩
    simp [active] at h⟩

def includeRest : Rest B E n ≃ ↥((active B E n)ᶜ) :=
  Equiv.ofBijective aside ⟨by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    simp only [aside,Subtype.mk.injEq,Sigma.mk.injEq,Sum.inr.injEq] at he
    cases he.1
    exact congrArg _ (eq_of_heq he.2),by
    rintro ⟨⟨i|i,f⟩,h⟩
    · simp [active] at h
    exact ⟨⟨i,f⟩,rfl⟩⟩

omit [NumberField K] in
theorem induction {R : ↥(active B E n) → Prop}
    (h : ∀ i x, R (named ⟨i,x⟩)) : ∀ d, R d := by
  intro d
  obtain ⟨⟨i,x⟩,rfl⟩ := includeMain.surjective d
  exact h i x

#print axioms includeMain
end Pack
end ErdosWoods.Comparison.Orders.Cascade
