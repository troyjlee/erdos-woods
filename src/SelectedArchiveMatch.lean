import SelectedArchiveMature
import SelectedArchiveDeliver
import SpectralPanel

/-! # Bench of a signal pair on the final time scales -/
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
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

variable {S : Finset ℕ} {w : ℕ} {ε₀ : ℝ}
open ErdosWoods.Comparison.Orders.Tree Tree.Archive Tree.Tiling.Palette.Instructions
variable (W : P.ReadyAt S w L H N f ε₀)
  {a b : ℝ} (R : V.Split r F S (fun v => (r.paired v).Q)
    (fun v => F.refineAt (Row.ratio y j) v w) a b)
  {G : ℕ}

open Cone WindowPrice Polar
variable {α b₀ X₀ Z₀ : Type} [Fintype α] [Fintype b₀] [Fintype X₀] [Fintype Z₀]
    [Nonempty X₀] [Nonempty Z₀] {A₀ : Env X₀} {A₁ : Env Z₀}
    (M₀ M₁ M₂ : Machine E (A₀.prod A₁) (α × b₀) P.Packets P.Dimensions)
    {κ : ℝ} (hk : 0 < κ)

   (h : P.Mature W R G)
   (he : M₀.t = W.t₀) (hp : M₀.prefixDepth = (G:ℝ)^250)
   (hs : ∀ i, W.t₀ i + 1 ≤ M₀.U)
   (hd : ∀ i, 0 ≤ M₀.d i ∧ M₀.d i + M₀.U ≤ (G:ℝ)^110)
   (hh : P.stocked W.Z₀ M₀ hk)
   (remote : Finset (FinPlace E)) (dis : Disjoint (points E S) remote)

def table :=
  P.panel (zero_le_one.trans (tol_scale w)) M₀ hk W.hy W.hm (tol_scale w) W.sub W.pr remote dis
    zero_lt_one
    (by intro a i; rw [he]; exact add_nonneg (hd a).1
          ((zero_le_one.trans W.pos).trans (W.depths.floor i)))
    (by intro i; rw [he]; exact hs i)
    (by intro j i hij; rw [he]; exact
          (add_le_add_right W.pos _).trans (W.depths.separated W.pos hij))
    W.Z₀ (P.stock_direct W.Z₀ M₀ hk hh fun a => by
      rw [hp]
      exact (hd a).2.trans (pow_le_pow_right₀ ((by norm_num : (1:ℝ) ≤ 2).trans h.scale)
        (by decide)))

#print axioms table
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
