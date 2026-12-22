import SelectedNullKernel
import OrdersFiltered

/-!
# Energy of an actual scalar order on the Galois board

The four terms in the filtered comparison use the physical intervals,
complex conjugation at each embedding and contacts of the full replicated
list at every finite place. The value is exactly the sum of two grid
energies times the field degree and inverse mesh width.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith.Local (norm_p_lt_one)
open scoped Classical
open Descent Real
open ErdosWoods.Comparison.Orders.Symmetric (contact)
open Null (Mode)
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] {t : ℚ}

open OAI.NumberTheory.Transcendence.Arith
open Selected Discount
variable [IsGalois ℚ E] (r : Radicals t E)
open ErdosWoods.Comparison.Four.Spectral (Size)
open ErdosWoods.Comparison.Orders.Symmetric (cross interaction prior)
variable {s : Size} (A : Layout s) (w : Bool → A.Piece → ℕ)
variable {D H N : ℕ} {f : Mode → ℕ → ℝ}

open Filtration
variable (S : Finset ℕ) (Q : ∀ v : FinPlace E, Prism v.resPrime E)
    {cuts : FinPlace E → Finset ℝ}
    (Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v))

def frequencyProfile (a : Board E A → ℕ) : Profile where
  gamma := Cost.form (frequencyCost A) a
  square := boardSquare A (Function.curry a)
  product := boardLength A (Function.curry a) * boardMass A (Function.curry a) /
    (Fintype.card Gal(E/ℚ) : ℝ)
  contact := finitePair A S Q Y (Function.curry a)

theorem frequency_exact (h : Null.Paired A w D H N f) (hs : Trace.Covers S H N)
    (hh : ∀ v, Homogeneous (Q v)) (sub : ∀ v, A.panelCuts v.resPrime ⊆ cuts v) :
    (frequencyProfile A S Q Y (Function.uncurry (r.strands A w))).energy (localDifferent E S) =
      Fintype.card Gal(E/ℚ) * (D:ℝ) *
        (Null.energy .principal (D*H*N) (f .principal) +
          Null.energy .twisted (D*H*N) (f .twisted)) := by
  rw [Profile.energy]
  simp only [frequencyProfile,Function.curry_uncurry]
  rw [frequency_form,r.mean_gamma _ _ h,r.board_square _ _ h,
    r.board_length _ _ h,r.board_mass _ _ h,r.strand_total _ _ h hs Q hh Y sub]
  have hn : (Fintype.card Gal(E/ℚ):ℝ) ≠ 0 := by positivity
  simp only [Null.normSq,Null.squares,Null.energy,Mode.disc,Mode.pole]
  field_simp
  ring

theorem recipe_exact {I : Type} [Fintype I] {B : Null.Book I}
    (p : Null.Plan B D H) (o : Null.Outer A D H N) (q : B.Label → ℕ)
    (hs : Trace.Covers S H N) (hh : ∀ v, Homogeneous (Q v))
    (sub : ∀ v, A.panelCuts v.resPrime ⊆ cuts v) :
    (frequencyProfile A S Q Y
      (Function.uncurry (r.strands A (B.colors A q)))).energy (localDifferent E S) =
      Fintype.card Gal(E/ℚ) * (D:ℝ) *
        (Null.energy .principal (D*H*N) (B.modes D (fun i => q i) .principal) +
          Null.energy .twisted (D*H*N) (B.modes D (fun i => q i) .twisted)) :=
  r.frequency_exact A _ S Q Y (p.paired o q) hs hh sub

#print axioms recipe_exact
end ErdosWoods.Comparison.Orders.Radicals
