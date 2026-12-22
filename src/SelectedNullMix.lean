import SelectedNullTaps
import SelectedNullFlatCost

/-!
# Exact polarization of the two-mode charge with a general test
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


variable (z : Weight A E) {g : Mode → ℕ → ℝ}

theorem mix_exact (h : Null.Paired A w D H N f) (k : Null.Paired A (r.flatten A z) D H N g)
    (hs : Trace.Covers S H N) (hh : ∀ v, Homogeneous (Q v))
    (sub : ∀ v, A.panelCuts v.resPrime ⊆ cuts v) :
    delta (frequencyEnergy A S Q Y) (r.strands A w) z =
      D * (Null.cross .principal (D*H*N) (f .principal) (g .principal) +
        Null.cross .twisted (D*H*N) (f .twisted) (g .twisted)) := by
  apply mul_left_cancel₀ (show (Fintype.card Gal(E/ℚ):ℝ) ≠ 0 by positivity)
  rw [← show _ = _ from r.energy_flat A w z S Q Y hh,delta,
    show r.strands A w + r.strands A (r.flatten A z) =
      r.strands A (w+r.flatten A z) by rfl]
  simp only [frequencyEnergy,r.frequency_exact A _ S Q Y (h.add k) hs hh sub,
    r.frequency_exact A _ S Q Y h hs hh sub,r.frequency_exact A _ S Q Y k hs hh sub,
    Pi.add_apply,Null.energy_add]
  ring

def TestCore (z : Weight A E) (L : ℝ) :=
  ∀ i : A.Piece, L ≤ i.val.lo → ∀ g, z g i = 0

omit [IsGalois ℚ E] in
theorem test_empty {L : ℝ} (hz : TestCore A z L) (hl : 2*L ≤ (↑(H*N:ℕ):ℝ)) (i : A.Piece)
    (hi : (↑(H*N:ℕ):ℝ) ≤ 2*i.val.lo) (b : Bool) :
    r.flatten A z b i = 0 := by
  simp [flatten,hz i (by linarith)]

theorem exact_test {L : ℝ} (h : Null.Paired A w D H N f) (hz : TestCore A z L)
    (hl : 2*L ≤ (↑(H*N:ℕ):ℝ)) (hs : Trace.Covers S H N) (hh : ∀ v, Homogeneous (Q v))
    (sub : ∀ v, A.panelCuts v.resPrime ⊆ cuts v) :
    delta (frequencyEnergy A S Q Y) (r.strands A w) z =
      D * (Null.cross .principal (D*H*N) (f .principal)
        (Null.tap A (r.flatten A z) D .principal) +
        Null.cross .twisted (D*H*N) (f .twisted)
          (Null.tap A (r.flatten A z) D .twisted)) :=
  r.mix_exact A w S Q Y z h (Null.tapped A _ h.outer (r.test_empty A z hz hl)) hs hh sub

#print axioms exact_test
end ErdosWoods.Comparison.Orders.Radicals
