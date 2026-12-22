import SelectedCascadeLanes
/-! From a block and a page to its place along a marked lane. -/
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


variable [Fintype J] [Fintype E] {B} {n : ℕ}

abbrev Room (B : J → Block K A) (E : Type) (n : ℕ) (p : J × Page B E n) :=
  (B p.1).D

def toLane (p : Σ i, Room B E n i) : Hop (active B E n) (n+1) :=
  let j : Rows B := ⟨p.1.1,p.2⟩
  let s := (line (.inl j : Index B E)).symm p.1.2
  (includeMain ⟨j,s.2⟩,s.1)

def unpack (p : Hop (active B E n) (n+1)) : Σ i, Room B E n i :=
  let l := includeMain.symm p.1
  ⟨(l.1.1,line (.inl l.1 : Index B E) (p.2,l.2)),l.1.2⟩

omit [NumberField K] in
theorem unpack_lane (p : Σ i, Room B E n i) : unpack (toLane p) = p := by
  obtain ⟨⟨j,s⟩,y⟩ := p
  dsimp only [unpack,toLane]
  rw [Equiv.symm_apply_apply,Prod.mk.eta,Equiv.apply_symm_apply]

omit [NumberField K] in
theorem lane_unpack (p : Hop (active B E n) (n+1)) : toLane (unpack p) = p := by
  obtain ⟨l,j⟩ := p
  obtain ⟨⟨⟨j',x⟩,f⟩,rfl⟩ := includeMain.surjective l
  dsimp only [unpack,toLane]
  rw [Equiv.symm_apply_apply]
  simp only [Equiv.symm_apply_apply]

def route : (Σ i, Room B E n i) ≃ Hop (active B E n) (n+1) :=
  ⟨toLane,unpack,unpack_lane,lane_unpack⟩

omit [NumberField K] in
theorem route_page (p : Σ i, Room B E n i) :
    line (route p).1.val.1 ((route p).2,(route p).1.val.2) = p.1.2 := by
  change line (.inl ⟨p.1.1,p.2⟩ : Index B E)
    (((line _).symm p.1.2).1, ((line _).symm p.1.2).2) = _
  exact Equiv.apply_symm_apply ..

#print axioms route
end Pack
end ErdosWoods.Comparison.Orders.Cascade
