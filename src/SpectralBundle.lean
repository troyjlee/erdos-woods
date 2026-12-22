import SpectralConservation
import OrdersSynthesis

/-!
# The filtered comparison for the actual two columns
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) (n : ℕ)
open ErdosWoods.Comparison.Orders.Symmetric (J rank)
open Filtration Filtration.Clip
open Filter
open scoped Topology
variable {L H N m K d Z C : ℕ} {f : ℕ → ℝ} {B : Finset ℕ}

variable {A t} {p : ℕ}
namespace Settings
variable (V : Settings A t m K d Z C)
namespace Presentation
variable {V r F n}
variable (P : V.Presentation r F (frequencyCost F) n p)
  {S : Finset ℕ} {Q : ∀ v : FinPlace E, Prism v.resPrime E}
  {cuts : FinPlace E → Finset ℝ}
  {Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v)}
  {a b : ℝ} (R : V.Split r F S Q Y a b)
  (L H N : ℕ) (f : ℕ → ℝ) (frame : ℝ)

def packet (i : P.plan.In) : Board E F → ℕ := fun x => P.plan.input x i
def residual (i : P.plan.Out) : Board E F → ℕ := fun x => P.plan.output x i

def bundle : Bundle P.plan.In P.plan.Out where
  packets := univ
  scalars := univ
  order i := frequencyProfile F S Q Y (P.packet i)
  scalar i := frequencyProfile F S Q Y (P.residual i)
  leaves i := ∑ l, (frequencyProfile F S Q Y (R.leaf (P.packet i) l)).energy
      (localDifferent E S) / R.shape.share l
  disc := localDifferent E S
  det := V.boardDet r F
  frame := frame
  symVolume := r.gridVolume F (V.trace F) (2*m) S L H N f
  symSquare := r.gridSquare (2*m) s L H N f
  height := r.gridHeight F (V.trace F) (2*m)
  correction := boardCorrection F (V.trace F) E (2*m)
  base := boardBase F (V.trace F) E (2*m)
  flag := r.gridFlag (2*m) S
  target := r.gridTarget F (V.trace F) (2*m)

theorem conserved (h : F.Follows (V.trace F) L H N f) :
    (P.bundle R L H N f frame).Conserved :=
  P.square h

def copies (E : Type) [Field E] [NumberField E] (s : Size) (n K m : ℕ) : ℝ :=
  Design.count (Class E s) n K * (Fintype.card (Rows (2*m)):ℝ)

theorem combined (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let U := P.bundle R L H N f frame
    U.dispersion + U.residue + U.archError ≤
      copies E s n K m * (a+b) + V.charge r F (frequencyCost F) n p -
        r.gridTarget F (V.trace F) (2*m) := by
  let c := frequencyCost (E:=E) F
  let cost (q : Board E F → ℕ) :=
    ∑ l, (frequencyProfile F S Q Y (R.leaf q l)).energy (localDifferent E S) / R.shape.share l
  have hi (q) (h : (V.extension r F).Offered q) :
      cost q - net F S Q Y q ≤ a + (V.extension r F).charge q * a + Cost.form c q := by
    have hh := R.dispersion q h
    unfold cost net
    unfold c
    linarith only [hh]
  have h := P.cost.combined (fun q => cost q - net F S Q Y q)
    (net F S Q Y) ha hb hi R.paired
  have he : copies E s n K m =
      2 * (Design.rawCount (Class E s) n K:ℝ) * Fintype.card (Rows (2*m)) := by
    simp [copies,Design.count]
  dsimp only
  rw [he]
  simp only [Bundle.dispersion,Bundle.residue,Bundle.archError,bundle,
    Recipe.inputs,Recipe.outputs,tally,net,cost,frequencyProfile,sum_sub_distrib] at h ⊢
  unfold packet residual
  linarith only [h]

theorem metricError (hy : Row.Ready y s.cut) :
    (P.bundle R L H N f frame).metricError ≤ frame := by
  exact sub_le_iff_le_add'.mpr (add_le_add (V.boardDet_le r F hy) le_rfl)

#print axioms conserved
#print axioms combined
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
