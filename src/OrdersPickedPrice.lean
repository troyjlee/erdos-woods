import OrdersPickedPrior

/-! # Mean extension loss of a restricted packet with the programmed parameters -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tuning
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical BigOperators
open Real Filter Finset Circuit WindowPrice ProbeCalculus Cone Tiling
variable {G l : ℕ}

open Residue
variable {K : Type} [Field K] [NumberField K] {D m k : ℕ}
   {s : Shape} {B ε : ℝ} {ι : Type} [Fintype ι] {M : Mesh ι} {A : Pattern K s k ι}

open Sweep.Bands
variable {S : Setup K D s m B ε}
    {R : Type} [Fintype R]

namespace Program
variable (P : Program S M A G l) (Y : Auxiliary.Pool R G)


open Palette Instructions

variable {α : Type} [Fintype α] [DecidableEq α]
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H : ℝ}
    {g : ℝ} (Z : P.V.Display G (G^2) G g) (W : System K)
    (p : Fin G) (C : Config P.V symbol penalty H (depth G) G (G^2))

namespace Picked
variable {P Y Z W p C}
  (a : P.Picked Y Z W p C) {X : Type} [Fintype X] (r : X → α) (b : Fin (G^2))
include a


theorem extend [Profiles] [Nonempty α] [DecidableEq X] (hr : Function.Injective r) :
    let L := C.batch p b P.V S.β P.method (P.sources penalty) r
    let T := P.timing Z
    let W' := C.runMatrix p (1 : Matrix X X (𝓞 K))
    let d := C.runDepth p (depth G) (0 : X → ℝ)
    (𝔼 i : Fin (G^40),
       (P.I.mass * Fintype.card (slices p α × X) * S.batch G * finrank ℚ K *
         (T.prefixDepth - 𝔼 o, C.initial p (depth G) o) * log (extension D G) -
         (W.C.cost (L.assayAt T (positions D G i * extension D G) W' d) -
          W.C.cost (L.assayAt T (positions D G i) W' d)))) ≤
      reserve K α G l * P.I.mass * Fintype.card (slices p α) * S.batch G := by
  have hd := zero_lt_one.trans S.low.gt
  let : NeZero (S.batch G) := ⟨P.packet.hb.ne'⟩
  have h := C.extension_mean (L₀:=G^40) (Δ:=G^8)
    p b P.V S.β P.method (P.sources penalty) P.eps Z W a.hb a.hH r (modulus D) hr
    (power_le P.one (by decide)) (by unfold depth; positivity) (P.margins a.hh).2
    (show 0 < extension D G from pow_pos hd _) (fun i => pow_pos hd _)
    (modulus_shift D G) a.longer le_rfl
  simp only [Fintype.card_fin] at h
  exact h

#print axioms extend
end Picked
end Program
end ErdosWoods.Comparison.Orders.Tree.Tuning
