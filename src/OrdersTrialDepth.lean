import OrdersTrialIncurred

/-! The normalized prior error is uniform through the entire selected progression. -/
set_option autoImplicit false
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tuning
open NumberField Real Filter Finset OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open scoped Classical BigOperators
open Tiling Palette Instructions Archive Radicals
open ErdosWoods.Comparison.Four.Spectral (Size)
variable {G l : ℕ} {K : Type} [Field K] [NumberField K] {D m k : ℕ}
   {s : Shape} {B ε : ℝ} {w₀ : Size} {F₀ : Discount.Layout w₀}
   {A : Pattern K s k F₀.Piece} {S : Setup K D s m B ε}

namespace Program
variable (P : Program S F₀.mesh A G l)


open Discount
variable {h C θ g : ℝ} {m' : ℕ} (hm : 0 < m') (p : Fin G)
    (Z : P.V.Display G (G^2) G g)
    {α : Type} [Fintype α] [Nonempty α]
    (F : Gal(K/ℚ) × Fin (G^2) × Fin (G^40) → Trial K)

local notation "REMOTE" => fun b => pool K (openPlaces p b P.V P.eps Z)
local notation "MASS" => Selection.measure p (Fin (S.batch G)) P.I α

theorem prior_average (W : WindowPrice.System K)
    (hf : ∀ i, (F i).factor = Trial.weight Gal(K/ℚ) (Fin (G^2)) (Fin (G^40)) MASS)
    (small : Finset (FinPlace K)) (hs : (∑ v ∈ small, v.place.weight) ≤ G)
    (hd : ∀ b, Disjoint small ((REMOTE) b))
    (ha : ∀ b, Instructions.Available p b P.V P.eps Z h C θ hm)
    (hc : 0 ≤ C) (hC : C ≤ G) (hh : Active.halfPower s ≤ G)
    (size : ℕ) (hinc : ∀ σ b j, (F (σ,b,j)).incurred s W.C small
        ((REMOTE) b) G size MASS) :
    Trial.avg univ F (fun t => t.prior W.C) ≤ size * (2/(G:ℝ)^70) := by
  let _ : NeZero G := ⟨p.pos.ne'⟩
  have hm' : (1:ℝ) ≤ S.batch G := (one_le_pow₀ P.one).trans P.num
  have hw : 0 < MASS := by
    unfold Selection.measure
    rw [Fintype.card_fin]
    have hi := P.I.mass_pos
    positivity
  exact Trial.prior_bound F hf hw s W.C small (REMOTE) hd hs
    (fun b => remote_bound (ha b) hc hC) hh P.strong size hinc

#print axioms prior_average
end Program
end ErdosWoods.Comparison.Orders.Tree.Tuning
