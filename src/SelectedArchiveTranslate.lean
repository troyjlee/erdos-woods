import SelectedArchiveCore
import SelectedArchiveForeign

/-! # The selected main rows are exactly rotated nominal boards -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals.Active
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral (Size)
open Selected Discount Filtration
open ErdosWoods.Comparison.Orders.Tree ErdosWoods.Comparison.Orders.Tree.Archive Cone WindowPrice
open scoped Classical BigOperators

variable {E : Type} [Field E] [NumberField E] {s : Size} {F : Layout s}
  {L : Shape} {κ e η δ Y t : ℝ}
  {X b : Type} [Fintype b] {A : Env X}
  {I : Sector} {q : Direction η L I}


variable (U : L.Leaf → Board E F → ℕ)
    (z : Raw E b A q) (ρ : Gal(E/ℚ)) (hk : 0 < κ) (he : 0 ≤ e)

def turnLabel (ρ : Gal(E/ℚ)) : Equiv.Perm Gal(E/ℚ) :=
  (Equiv.mulLeft ρ⁻¹).trans (Equiv.inv _)

theorem solo_turn (t : ℝ) :
    (z.rotate ρ).solo (tag U hk he) t =
      ∑ l, ∑ τ, ∑ i ∈ target U l (τ⁻¹ * ρ),
        z.line l τ (Circuit.markerBand (i.val.scale κ hk) l he) t := by
  rw [solo_eq]
  refine sum_congr rfl fun l _ => ?_
  unfold lines
  have hs := selected (U l) (fun x => (z.rotate ρ).line l x.1⁻¹
    (Circuit.markerBand (x.2.val.scale κ hk) l he) t)
  refine hs.trans ?_
  rw [Fintype.sum_prod_type,←Equiv.sum_comp (turnLabel ρ)]
  refine sum_congr rfl fun τ _ => ?_
  simp only [turnLabel,Equiv.trans_apply,show Equiv.mulLeft ρ⁻¹ τ = ρ⁻¹*τ from rfl,Equiv.inv_apply,mul_inv_rev,
    inv_inv,target,sum_filter,Raw.line_rotate,mul_inv_cancel_left]

#print axioms solo_turn
end ErdosWoods.Comparison.Orders.Radicals.Active
