import SelectedArchiveMast
import OrdersFieldLift

/-! # Transport the simultaneous integral lift without changing any layer determinant -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals.Archive
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral (Size)
open ErdosWoods.Comparison.Orders.Symmetric (interaction)
open Discount
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (v : FinPlace E) {s : Size} (A : Layout s) (Q : Prism v.resPrime E)
    {C : Finset ℝ} (Y : Haar.Division (Haar.base v.resPrime) C)
    {γ : Type} (w : Board E A → γ → ℕ) {B : Band}
    {g : Gal(E/ℚ)} {i : ℕ} {I : A.Piece} {z : Slot v.resPrime E}
open Filtration
open ErdosWoods.Comparison.Orders.Symmetric (Pairing)
open Jet (Stage multiple shiftedValue)
variable {β : Type} [LinearOrder β] [Fintype β] {N : β → ℕ} [Fintype γ]
    {X : γ → Column N → E} {Z : γ → Column N → 𝓞 E} {d : 𝓞 E}
    {o : Board E A → Column N → ℕ} {V : Board E A → β → Pairing (𝓞 E)}
    (L : ∀ x : Board E A, Lift X (w x) (o x)
      (fun k => (V x k).map (algebraMap (𝓞 E) E)) 1)
    (H : β → Stage Q)

def scalarLoss (f : Board E A → E) (B : Band) :=
  ∑ g : Gal(E/ℚ), ∑ I : A.Piece, ∑ i ∈ A.hits v.resPrime (Haar.sample B) I,
    shiftedValue (location v i g) (f (g,I))

omit [NumberField E] [IsGalois ℚ E] in
private theorem rebased {q q' : γ → ℕ} {o o' : Column N → ℕ}
    {V V' : β → Pairing (𝓞 E)}
    (l : Lift X q o (fun k => (V k).map (algebraMap (𝓞 E) E)) 1)
    (h : Nonempty (l.Integral 1 d Z)) (hq : q' = q) (ho : o' = o) (hv : V' = V) :
    ∃ l' : Lift X q' o' (fun k => (V' k).map (algebraMap (𝓞 E) E)) 1,
      Nonempty (l'.Integral 1 d Z) ∧ ∀ n, multiple l' n = multiple l n := by
  subst q' o' V'
  exact ⟨l,h,fun _ => rfl⟩

theorem carriage (hB : B ∈ Y.parts)
    (h : ∀ x, Nonempty ((L x).Integral 1 d Z))
    (ho : ∀ (g : Gal(E/ℚ)) (I : A.Piece) i, i ∈ A.hits v.resPrime (Haar.sample B) I →
      Stage.vector N H (location v i g) = o (g,I))
    (hm : ∀ (g : Gal(E/ℚ)) (I : A.Piece) i, i ∈ A.hits v.resPrime (Haar.sample B) I →
      ∀ a : Column N, 0 < o (g,I) a →
        (V (g,I) a.1).map Q.of = (H a.1).matrix (location v i g)) :
    ∃ R : Stage.FieldLifts N H (slots v A B) X ((channels v A Q Y w).orderAt B),
      Nonempty (R.Integral 1 d Z) ∧ ∀ n,
        R.loss n = scalarLoss v A (fun x => multiple (L x) n) B := by
  let mat (z : Slot v.resPrime E) : β → Pairing (𝓞 E) :=
    if h : z ∈ slots v A B then V (cell v A B z h) else fun _ => 1
  have vec (z : Slot v.resPrime E) (hz : z ∈ slots v A B) :
      Stage.vector N H z = o (cell v A B z hz) := by
    obtain ⟨g,I,i,hi,rfl⟩ := find v A hz
    rw [cell_here v A hi]
    exact ho g I i hi
  have agree (z : Slot v.resPrime E) (hz : z ∈ slots v A B) :
      mat z = V (cell v A B z hz) := dite_eq_left hz

  choose moved hmoved hdet using fun z hz => rebased (L (cell v A B z hz)) (h _)
    (cell_order v A Q Y w hB hz) (vec z hz) (agree z hz)
  have matchActive : ∀ z ∈ slots v A B, ∀ a : Column N, 0 < Stage.vector N H z a →
      (mat z a.1).map Q.of = (H a.1).matrix z := by
    intro z hz a ha
    obtain ⟨g,I,i,hi,rfl⟩ := find v A hz
    rw [agree _ hz,cell_here v A hi]
    rw [ho g I i hi] at ha
    exact hm g I i hi a ha
  refine ⟨⟨mat,matchActive,moved⟩,⟨fun z hz => Classical.choice (hmoved z hz)⟩,?_⟩
  intro n
  rw [Stage.FieldLifts.loss,sum_slots,scalarLoss]
  refine sum_congr rfl fun g _ => sum_congr rfl fun I _ => sum_congr rfl fun i hi => ?_
  let hz := here v A (g:=g) hi
  rw [dite_eq_left hz]
  change shiftedValue _ (multiple (moved _ hz) n) = _
  rw [hdet _ hz,cell_here v A hi]

#print axioms carriage
end ErdosWoods.Comparison.Orders.Radicals.Archive
