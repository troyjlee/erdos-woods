import SpectralDualRows

/-!
# Estimate each ordered comparison against its original scalar
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (J rank Rows)
open Selected Relative Descent Discount Filtration Filtration.Clip
open scoped Classical
variable {q : Ratio} {E : Type} [Field E] [NumberField E]
  (r : Radicals q.value E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) {n m K d Z C : ℕ}

namespace Settings
variable {A t} (V : Settings A t m K d Z C)
variable [IsGalois ℚ E] (S : Finset ℕ) (Q : ∀ v : FinPlace E, Prism v.resPrime E)
    {cuts : FinPlace E → Finset ℝ}
    (Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v))

open Null


variable {D H N : ℕ} {δ u : ℝ} {k a : ℕ}

theorem companion_price (o : Outer F D H N) (hl : A.domain.hi ≤ H)
    (L : Ledger (unitCost F S Q Y) (stamp r F V.B) (r.pointsAt A F).core (cushion E D H) δ)
    (hm : (↑(2*m*C:ℕ):ℝ) ≤ allowance C m) (hd : (K:ℝ)*d ≤ allowance C m)
    (x z : Board E F → ℕ) (h : (V.extension r F).Twin x z)
    (hu : u ≤ extraCost (cushion E D H) δ C m k a d) :
    u - net F S Q Y z + net F S Q Y (fun i => min (x i) (z i)) +
        net F S Q Y (fun i => max (x i) (z i)) ≤
      allowance C m ^ 2 * auxRate (cushion E D H) δ K k a - Cost.form (frequencyCost F) x := by
  obtain ⟨q,e,hq,he,h₀,hx⟩ :=
    V.fits.residual (r.pointsAt A F) (2*m*C) V.steps V.space h.first V.large
  have hw := L.residual hq he h₀ hx hm V.steps hd
  have hn := V.net_sorted r F S Q Y o hl h
  have hp := pair_price (k:=k) (a:=a) V.steps L.tolerance L.bound hd
  have he' : net F S Q Y x = unitCost F S Q Y x - Cost.form (frequencyCost F) x := rfl
  linarith only [hu,hn,hp,hw,he']

#print axioms companion_price
end Settings
end ErdosWoods.Comparison.Orders.Radicals
