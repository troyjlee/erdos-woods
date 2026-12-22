import SpectralProducts
import SelectedNullTransfer
import SelectedNullShade
import SpectralSheet

/-!
# The actual slots, sides, and marked classes of the two columns

A class is determined by an automorphism and a mark. It does not
depend on the refinement of the outer frequency mesh.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount Filtration Filtration.Clip
open scoped Classical
variable {q : Ratio} {E : Type} [Field E] [NumberField E]
  (r : Radicals q.value E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) {n m K d Z C : ℕ}

abbrev Board (E : Type) [Field E] [NumberField E] (F : Layout s) := Gal(E/ℚ) × F.Piece
abbrev Code (s : Size) := Option ↥(s.slots.toFinset)
abbrev Class (E : Type) [Field E] [NumberField E] (s : Size) := Gal(E/ℚ) × Code s

def forget (w : Code s) : Option Slot := w.map Subtype.val

theorem forget_inj : Function.Injective (forget (s:=s)) := by
  rintro (_|i) (_|j) h
  · rfl
  · simp only [forget,Option.map_none,Option.map_some] at h
    cases h
  · simp only [forget,Option.map_none,Option.map_some] at h
    cases h
  · exact congrArg some (Subtype.ext (Option.some.inj h))

def code (a : A.Label) : Code s :=
  if h : ∃ x, A.mark a = some x then
    some ⟨h.choose,List.mem_toFinset.mpr (Haar.lookup_some.mp h.choose_spec).1⟩
  else none

theorem decode (a : A.Label) : forget (code A a) = A.mark a := by
  unfold code
  split
  next h => exact h.choose_spec.symm
  next h =>
    change none = A.mark a
    cases he : A.mark a
    · rfl
    · exact (h ⟨_,he⟩).elim

def cls (x : Board E F) : Class E s :=
  (x.1,code F (r.cellLabel F x.1 x.2))

def freq (x : Board E F) : ℝ := x.2.val.lo

theorem one_freq (x : Board E F) : 1 ≤ freq F x :=
  F.start.ge.trans (F.cells.under _ x.2.property x.2.val.lo_mem).1

def pointsAt : Null.Sites A (Board E F) :=
  Null.Sites.make A (freq F) (fun x => r.shade x.1) (one_freq F)

theorem in_core {x : Board E F} :
    x ∈ (r.pointsAt A F).core ↔ freq F x < A.domain.hi := Iff.rfl

def corePiece (x : Board E F) := ((r.pointsAt A F).site x).2

theorem core_at {x : Board E F} (hx : x ∈ (r.pointsAt A F).core) :
    freq F x ∈ (r.corePiece A F x).val :=
  ((r.pointsAt A F).correct x hx).2

theorem core_main {x : Board E F} (hx : x ∈ (r.pointsAt A F).core) (b : Bool) :
    F.main (b,x.2) = A.main (b,r.corePiece A F x) :=
  (F.main_at (b,x.2) x.2.val.lo_mem).trans (A.main_at (b,r.corePiece A F x) (r.core_at A F hx)).symm

theorem core_code {x : Board E F} (hx : x ∈ (r.pointsAt A F).core) (b : Bool) :
    code F (b,x.2) = code A (b,r.corePiece A F x) := by
  apply forget_inj
  rw [decode,decode]
  exact (F.mark_at (b,x.2) x.2.val.lo_mem).trans (A.mark_at (b,r.corePiece A F x) (r.core_at A F hx)).symm

#print axioms core_code
end ErdosWoods.Comparison.Orders.Radicals
