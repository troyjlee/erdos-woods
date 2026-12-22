import SpectralStable
import SpectralHits
import RelativeVolume

/-!
# Matching each arithmetic row to its absolute requests

A request at level i and automorphism g lies in column col(g).
Any frequency landing in a piece of that column carries exactly
the integral matrix of the corresponding sheet label, at every
symmetric degree.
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
variable {q : Ratio} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals q.value E) (v : FinPlace E) {s : Size} (A : Layout s)
  (D : DualPair v.resPrime r.coeff.val.toRingHom)
  {u : ℝ} {i : ℕ} (g : Gal(E/ℚ))

def location (i : ℕ) (g : Gal(E/ℚ)) : Jets.Slot v.resPrime E :=
  (i,embeddings (extend v.embedding) g)

theorem location_inj {i j : ℕ} {g h : Gal(E/ℚ)}
    (e : location v i g = location v j h) : i = j ∧ g = h :=
  ⟨congrArg Prod.fst e,(embeddings (extend v.embedding)).injective (congrArg Prod.snd e)⟩

theorem location_surj (k : Jets.Slot v.resPrime E) :
    ∃ i g, location v i g = k :=
  ⟨k.1,(embeddings (extend v.embedding)).symm k.2,Prod.ext rfl (Equiv.apply_symm_apply ..)⟩

theorem location_restrict (i : ℕ) :
    restrictSlot r.coeff.val.toRingHom (location v i g) = r.indexAt v i (r.col g) := by
  rw [indexAt,r.branch_col]
  rfl

def cellLabel (I : A.Piece) : A.Label := (r.col g,I)

theorem sheetRows_at {I : A.Piece} (hi : i ∈ A.hits v.resPrime u I) :
    r.table v s u (restrictSlot r.coeff.val.toRingHom (location v i g)) =
      r.sheetRows A (r.cellLabel A g I) := by
  rw [r.location_restrict,table,r.entry_at,sheetRows,cellLabel,A.mark_hit hi]

theorem plain_at {I : A.Piece} (hi : i ∈ A.hits v.resPrime u I)
    (t : A.Piece → ℕ) (n : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    r.plainAt v D s u (location v i g) =
      D.Q.of.mapMatrix ((r.sheet A t n hw).mark g⁻¹ (r.cellLabel A g I)) := by
  rw [plainAt,absoluteMatrix,r.sheetRows_at v A g hi]
  simp only [location,Equiv.symm_apply_apply]
  rfl

def rowAt (I : A.Piece) {n : ℕ} (k : Rows n) : Rows n → 𝓞 E :=
  rho n (Relative.constants (r.sheetRows A (r.cellLabel A g I)) g) k

theorem row_at {I : A.Piece} (hi : i ∈ A.hits v.resPrime u I) {n : ℕ} (k : Rows n) :
    D.Q.of ∘ r.rowAt A g I k = rho n (r.plainAt v D s u (location v i g)) k := by
  rw [r.plain_at v A D g hi (fun _ => 0) n le_rfl]
  change _ = rho n ((Relative.constants (r.sheetRows A (r.cellLabel A g I)) g).map D.Q.of) k
  rw [← rho_map]
  rfl

variable {y : ℕ} {j : Row} (R : Radicals (Row.ratio y j).value E)

theorem count_location (s : Size) (hu : 1 ≤ u) (i : ℕ) :
    (R.requests v s u).count (location v i g) = Haar.multiplicity s v.resPrime (R.col g) i u := by
  rw [requests,expand_count,List.count_reverse,R.location_restrict,R.period_count v s hu]

theorem count_main (hu : 1 ≤ u) {I : A.Piece} (hi : i ∈ A.hits v.resPrime u I) :
    (R.requests v s u).count (location v i g) = A.main (R.cellLabel A g I) := by
  rw [R.count_location v g s hu,cellLabel,A.main_hit hi]

#print axioms row_at
#print axioms count_main
end ErdosWoods.Comparison.Orders.Radicals
