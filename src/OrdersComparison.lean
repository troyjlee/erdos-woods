import OrdersCommonRegister
import OrdersTransition

/-!
# Returning a one-step comparison to scale zero

Use domination on the new list and the single-place product formula
on the old list. The finite digit alphabet is only used locally.
-/

set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Shadow
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal Cone ProbeCalculus SectorTap
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {D X : Type} [Finite D] [Nonempty D] [Finite X] [Nonempty X]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {A : Env X} {B : Env D}
variable {c : Cut} {J S : Type} [Fintype J] [Finite S]
variable {H R ℓ ε : ℝ} {r : J → ℝ}
variable {b : Module.Basis S ℤ (𝓞 K)}
variable {f : X → J → 𝓞 K}

variable {Y Z : Type} [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
variable {E : Env Y} {F : Env Z} {p q γ θ : ℝ}

open WindowPrice
variable {v : FinPlace K} {κ : ℝ}
  {T V : Test K (A.prod B)} {Q U : Test K ((A.prod E).prod F)}
  {f₀ f₁ δ w : ℝ}

/-- Individual model data on a common extension. The fresh alphabet
is the extra factor with environment E. -/
structure Exchange (L : ScaledModel v κ)
    (T V : Test K (A.prod B)) (Q U : Test K ((A.prod E).prod F))
    (f₀ f₁ δ w : ℝ) where
  old : ∃ p, Transparent A B (T.read L) p f₀
  new : ∃ q, Transparent (A.prod E) F (Q.read L) q f₁
  digits : Reading L.series E
  charge : digits.cost = Asymptotic.const L.U δ
  restore : (before (V.read L) digits (Q.read L)).cost ≤
    (after (T.read L) (U.read L)).cost + Asymptotic.const L.U w

theorem Exchange.numeric [Profiles] {L : ScaledModel v κ}
    (c : Exchange L T V Q U f₀ f₁ δ w) :
    L.testPrice.cost V - L.testPrice.cost T + δ ≤
      L.testPrice.cost U - L.testPrice.cost Q + (w + f₀ + f₁) := by
  obtain ⟨p,hp⟩ := c.old
  obtain ⟨q,hq⟩ := c.new
  rw [←Asymptotic.const_le (u:=L.U)]
  simp only [map_sub,map_add,L.const_testPrice]
  rw [←c.charge]
  exact restored hp hq _ c.restore

theorem compare [Profiles] (P : System K) (hk : 0 < κ)
    (hT : T.Taps) (hQ : Q.Taps) (hV : V.Pure) (hU : U.Pure)
    (step : ∀ L : ScaledModel v κ, Nonempty (Exchange L T V Q U f₀ f₁ δ w)) :
    P.C.cost V - P.C.cost T + δ ≤
      P.C.cost U - P.C.cost Q + (w + f₀ + f₁) + κ * (V.fee / v.place.weight) := by
  have hw : (P.W v κ).cost V - (P.W v κ).cost T + δ ≤
      (P.W v κ).cost U - (P.W v κ).cost Q + (w + f₀ + f₁) := by
    transfer_price P.W_transfer v hk
    intro L
    exact (step L).some.numeric
  rw [P.taps v hk hT,P.taps v hk hQ] at hw
  linarith only [hw,P.dom v hk hU,P.pf_single v hk hV]

#print axioms compare
end ErdosWoods.Comparison.Orders.Tree.Shadow
