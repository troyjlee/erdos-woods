import SpectralSerial

/-!
# Initial and terminal cases of packet operations
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Sum (inl inr)
open scoped Classical
variable {E : Type} [Field E] {ι κ ν μ X : Type}
  [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ]
  {A : Scene E X ι} {B : Scene E X κ} {C : Scene E X ν} {D : Scene E X μ}
variable {I J K H : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype H]
  {q : X → I → ℕ} {r : X → J → ℕ} {s : X → K → ℕ} {t : X → H → ℕ}

def voidOrder (X : Type) : X → Empty → ℕ := fun _ => Empty.elim

def blank (E X : Type) [Field E] := packets E (voidOrder X)

namespace Scene
omit [Fintype ι] in
theorem drop_left (A : Scene E X ι) :
    ((blank E X).pair A).Names A (Equiv.emptySum Empty ι).symm :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

omit [Fintype ι] in
theorem drop_right (A : Scene E X ι) :
    (A.pair (blank E X)).Names A (Equiv.sumEmpty ι Empty).symm :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

omit [Fintype ι] in
theorem add_right (A : Scene E X ι) :
    A.Names (A.pair (blank E X)) (Equiv.sumEmpty ι Empty) where
  order := by
    rintro x (i|i)
    · rfl
    · exact i.elim
  rows := by intro x; ext (i|i) (j|j) <;> first | rfl | exact i.elim | exact j.elim

omit [Fintype ι] [Fintype κ] [Fintype I] in
theorem Names.pair_right {e : κ ≃ ι} (h : A.Names B e) (U : Scene E X I) :
    (A.pair U).Names (B.pair U) (e.sumCongr (Equiv.refl I)) where
  order := by
    rintro x (i|i)
    · exact h.order x i
    · rfl
  rows := by
    intro x
    unfold pair
    simp only [h.rows x]
    ext (i|i) (j|j) <;> rfl

end Scene

namespace Process

def idle (A : Scene E X ι) : Process A A (voidOrder X) (voidOrder X) where
  grade := Empty.elim
  move := Move.identity _ _
  unit := Move.unit_identity _ _

def pull {e : κ ≃ ι} (F : Process A C q r) (h : A.Names B e) :
    Process B C q r where
  grade := F.grade
  move := F.move.rename (h.pair_right _) (Scene.names_self _) (fun _ _ => id)
  unit := F.unit.rename _ _ _

def supply (F : Process (blank E X) A q r) :
    Move (packets E q) (A.pair (packets E r)) (prior F.grade) :=
  F.move.rename (Scene.drop_left _) (Scene.names_self _) (fun _ _ => id)

def dispose (F : Process A (blank E X) q r) :
    Move (A.pair (packets E q)) (packets E r) (below F.grade) :=
  F.move.rename (Scene.names_self _) (Scene.drop_left _) (fun _ _ => id)

omit [Fintype J] in
theorem unit_dispose (F : Process A (blank E X) q r) : F.dispose.UnitVolume :=
  F.unit.rename _ _ _

omit [Fintype J] [Fintype ι] in
theorem unit_supply (F : Process (blank E X) A q r) : F.supply.UnitVolume :=
  F.unit.rename _ _ _

def append (A : Scene E X ι) (F : Process (blank E X) B q r) :
    Process A (A.pair B) (join (voidOrder X) q) (join (voidOrder X) r) :=
  ((idle A).pair F).pull A.drop_right

#print axioms append
end Process
end ErdosWoods.Comparison.Orders.Filtration
