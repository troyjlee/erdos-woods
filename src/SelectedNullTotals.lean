import SelectedNullPaid

/-!
# Contacts summed over all places of a finite prime set

No regularity, Galois compatibility across places, or restrictions on
ramification are imposed on the meshes. The panels only need to separate
the endpoints of the given layout.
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
variable [IsGalois ℚ E] (r : Radicals t E) (v : FinPlace E) (P : Prism v.resPrime E)
open ErdosWoods.Comparison.Four.Spectral (Size)
open ErdosWoods.Comparison.Orders.Symmetric (cross interaction prior)
variable {s : Size} (A : Layout s) (w : Bool → A.Piece → ℕ)

variable {D H N : ℕ} {f : Mode → ℕ → ℝ}

def finitePair (S : Finset ℕ) (Q : ∀ v : FinPlace E, Prism v.resPrime E)
    {cuts : FinPlace E → Finset ℝ}
    (Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v))
    (z : Weight A E) : ℝ :=
  ∑ v ∈ points E S, v.place.weight * (Y v).estimate
    (fun u => interaction (Q v) (enumerate v A z u))

theorem strand_total (h : Null.Paired A w D H N f) {S : Finset ℕ} (hs : Trace.Covers S H N)
    (Q : ∀ v : FinPlace E, Prism v.resPrime E) (hh : ∀ v, Homogeneous (Q v))
    {cuts : FinPlace E → Finset ℝ}
    (Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v))
    (sub : ∀ v, A.panelCuts v.resPrime ⊆ cuts v) :
    finitePair A S Q Y (r.strands A w) =
      Fintype.card Gal(E/ℚ) * (localDifferent E S / 2 * Null.normSq D H N f +
        D * (Null.contact .principal (D*H*N) (f .principal) (f .principal) +
          Null.contact .twisted (D*H*N) (f .twisted) (f .twisted) -
          log 4/2 * Null.pair (D*H*N) (f .twisted) (f .twisted) 1)) := by
  have ht : 2 ∈ S := by
    refine hs.2 _ Nat.prime_two ?_
    have hi := A.high
    rw [h.outer.finish] at hi
    have hi' : Four.Spectral.limit s ≤ H*N+1 := by exact_mod_cast hi
    unfold Four.Spectral.limit at hi'
    omega
  unfold finitePair
  simp_rw [fun v => r.strand_estimate v (Q v) A w (Y v) (hh v) h (sub v)]
  rw [← Null.offCost_sum h.outer.resolution hs ht h.large _ h.low,
    ← weight_sum E hs.1,localDifferent,sum_div,sum_mul,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun v _ => by ring

#print axioms strand_total
end ErdosWoods.Comparison.Orders.Radicals
