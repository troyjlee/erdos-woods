import SpectralAccuracy
import SpectralSplitTarget

/-!
# Concrete transfer and scalar estimates sufficient for a row

The finite comparisons are required for one sufficiently fine set of
panels, after the symmetric power, presentation and primes have been
chosen. The prime set may grow with the presentation.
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

open Settings Settings.Presentation

variable {ε : ℝ} {p : ℕ}

def ScalarBounds (s : Size) : Prop :=
  ∀ (A : Layout s) (t : A.Piece → ℕ) (B : Null.Book A.Label) (C n D H : ℕ)
    (R η ε : ℝ), 0 < ε → 0 < C → 0 < n → A.Narrow → A.Enough t → A.Rational →
    Null.Fits A B R η → Null.Physical s D → Null.Resolves A D → 2*A.domain.hi ≤ H →
    Null.Plan B D H → Splitting r A t B C n D H ε

namespace Settings.Presentation
variable {A F t r n} {V : Settings A t m K d Z C}
  (P : V.Presentation r F (frequencyCost F) n p)

def PricedPanels (S : Finset ℕ) (D H N : ℕ) (f : ℕ → ℝ) (ε : ℝ) (w : ℕ) :=
  ∀ {a b : ℝ} (R : V.Split r F S (fun v => (r.paired v).Q)
    (fun v => F.refineAt (Row.ratio y j) v w) a b), P.Priced R D H N f ε

end Settings.Presentation

def Transfer (s : Size) : Prop :=
  Row.Ready y s.cut →
  ∀ (A : Layout s) (t : A.Piece → ℕ) (catalog : Null.Book A.Label) (K C : ℕ)
    (F : Layout s) (n D H N : ℕ) (f : ℕ → ℝ), Null.Outer F D H N →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, 0 < m →
    ∀ (p d Z : ℕ) (V : Settings A t m K d Z C)
      (P : V.Presentation r F (frequencyCost F) n p), V.B = catalog →
      F.Follows (V.trace F) D H N f → F.Enough (V.trace F) →
        ∀ᶠ B : Finset ℕ in atTop, ∃ w, P.PricedPanels (B.filter Nat.Prime) D H N f ε w

theorem panels_exist {k D : ℕ}
    (V : Settings A t m K d Z C) (P : V.Presentation r F (frequencyCost F) n p)
    (o : Null.Outer F D H N)
    (split : SplittingAt r A t V.B C n K k D H N ε)
    (hk : K ≤ m) (hl : m ≤ Z) (hu : Z ≤ m*C) (hd : K*d ≤ 2*Z+K)
    (hz : ∃ l : ℕ, Z = (2^k-1) * 2^l)
    (raw : ∀ᶠ B : Finset ℕ in atTop, ∃ w,
      P.PricedPanels (B.filter Nat.Prime) D H N f ε w) :
    ∃ (S : Finset ℕ) (w : ℕ) (a b : ℝ)
      (R : V.Split r F S (fun v => (r.paired v).Q)
        (fun v => F.refineAt (Row.ratio y j) v w) a b),
      r.Covered F (V.trace F) H N S ∧ 0 ≤ a ∧ 0 ≤ b ∧
      Presentation.factor E s n K * (a+b) ≤ 2 * (m:ℝ)^2 * ε ∧ P.Priced R D H N f ε := by
  obtain ⟨B,hc,w,hw⟩ := ((r.cover_grid F (V.trace F) H N).and raw).exists
  obtain ⟨a,b,ha,hb,⟨R⟩,hc'⟩ := split F o m hk d Z hl hu V.space hd hz V rfl _
    hc.trace _ (fun v => (r.paired v).hom) (fun v => F.refineAt (Row.ratio y j) v w)
    (fun v => F.refine_subset (Row.ratio y j) v w)
  refine ⟨_,_,a,b,R,hc,ha,hb,?_,hw R⟩
  unfold Presentation.factor
  linarith only [hc']

#print axioms panels_exist
end ErdosWoods.Comparison.Orders.Radicals
