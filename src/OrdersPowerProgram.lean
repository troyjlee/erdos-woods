import OrdersPowerInitial
import OrdersPowerLayer
import OrdersSelection
import SpectralPacketFormula

/-! # A selected raw coordinate meets the calibrated radius -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tuning
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical BigOperators
open Real Filter Finset Circuit WindowPrice ProbeCalculus Cone Tiling
open ErdosWoods.Comparison.Four.Spectral (Size)
open Residue Palette Instructions Radicals Schedule Discount

variable {G l : ℕ} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {D m k : ℕ}
   {s : Shape} {B ε : ℝ} {w₀ : Size} {F₀ : Discount.Layout w₀}
   {A : Pattern K s k F₀.Piece} {S : Setup K D s m B ε}
   {α : Type} [Fintype α] [DecidableEq α]
   {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H : ℝ}
   {R : Type} [Fintype R]

namespace Program
variable (P : Program S F₀.mesh A G l)
    (p : Fin G) (b : Fin (G^2))
    (C : Config P.V symbol penalty H (depth G) G (G^2))
    (r : R → α) (J : R → s.Leaf → Board K F₀ → ℕ)
    (ρ : Gal(K/ℚ)) {ξ : ℝ}
    (hπ : ∀ x, penalty x = 0 ∨ penalty x = whole m D l)
    (hs : Shows J ρ r A symbol)
    (hj : ∀ i l w, J i l w ≤ 1)
    (he : ε + G * (k * tolerance G) ≤ ξ)


include hπ hs hj he
theorem batch_power (hB : ModO.repConstant S.β + B = Residue.Family.margin S.β)
    (i : slices p α × R) (j : s.Leaf) :
    Active.Energy j
      (((C.batch p b P.V S.β P.method (P.sources penalty) r).rawSignal i).rotate ρ)
      (Active.radius (J i.2 j) j (freeWidth p penalty (S.base G) i.1)
        (C.elapsed p P.V S.β i.1 j) ξ) := by
  apply Raw.rotate_power
  apply PacketBatch.raw_power
  intro hf₀
  let a := insertAt p r i
  have hf := P.good
  rw [hB] at hf
  let _ : Fintype (Source.run (P.V.path S.β (C.itinerary p b r i))
      (P.packet.seed S.β S.R _ (P.layers (penalty:=penalty) a) P.dir)).X := hf₀
  refine P.packet.run_power S.β S.R (P.layers (penalty:=penalty) a) S.height hf
    (P.V.path_stable S.β (C.itinerary p b r i)) j P.dir ?_
  have hd : 0 ≤ tolerance G := by unfold tolerance; positivity
  have hh := (C.signal_width p b P.V S.β r J ρ hs hj hd i j).2
  have hw := width_selected p r (penalty:=penalty) (fun x => by
    rcases hπ x with h | h
    · exact h.ge
    · exact (whole_nonneg S.low.gt).trans_eq h.symm) (S.base G) i
  rw [P.tile_width hπ]
  have hshare : 0 ≤ s.share j := by unfold Shape.share; positivity
  unfold Active.radius
  linarith only [mul_le_mul_of_nonneg_left hw hshare,he,hh]

#print axioms batch_power
end Program
end ErdosWoods.Comparison.Orders.Tree.Tuning
