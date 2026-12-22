import OrdersPoolStep

/-!
# One-step comparison of net prices

The normalization by the root mass can be performed after this bound.
The only errors are listed explicitly and are independent of how many
compatible linear output tests are requested.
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
variable {H ℓ ε : ℝ}
variable {b : Type} [Fintype b] {α μ ν : Type} [Fintype α] [Fintype μ] [Fintype ν]
variable {f : X → J → 𝓞 K}

variable {Y Z : Type} [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
variable {E : Env Y} {F : Env Z} {p γ θ : ℝ}

open WindowPrice
variable {v : FinPlace K} {κ : ℝ}
  {T V : Test K (A.prod B)} {Q U : Test K ((A.prod E).prod F)}
  {f₀ f₁ δ w : ℝ}

variable {s : Shape} {I : Sector} {η : ℝ} {q : Direction η s I}
  {r : s.Leaf → 𝓞 K} {t d e : ℝ}
  {R Y' : α → Raw K b (pool A B E F) q}
  {C C' : α → Circuit K b (pool A B E F) q}
  {M : μ → Mark K α s} {O : ν → Output.Request K (α × b)}

theorem digits_total {ι : Type} [Fintype ι] {Y : ι → Type}
    [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    (L : Series u) (I : ι → Sector) (ht : 0 ≤ t) :
    (total L (Env.pi fun i => Env.atom (I i) (Y i)) t).cost =
      Asymptotic.const u (∑ i, (I i).mass*t*log (Nat.card (Y i))) := by
  rw [total_pi,map_sum]
  exact Finset.sum_congr rfl (fun i _ => total_cost L (.full (I i)) (Y i) ht)

def net (P : System K) {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (T V : Test K A) (value : ℝ) := P.C.cost V - P.C.cost T - value

theorem Step.cold (P : Step v κ t d e r R Y' C C' T V Q U M O)
    (Z₀ : System K) (hk : 0 < κ) (hT : T.Taps) (hQ : Q.Taps) (hV : V.Pure) (hU : U.Pure)
    (h₀ : ∀ L : ScaledModel v κ, ∃ p, Transparent A B (T.read L) p f₀)
    (h₁ : ∀ L : ScaledModel v κ, ∃ q, Transparent (A.prod E) F (Q.read L) q f₁)
    (hδ : ∀ L : ScaledModel v κ, (total L.series E t).cost = Asymptotic.const L.U δ)
    (b₀ b₁ Δ : ℝ) (hΔ : b₁ - b₀ ≤ δ + Δ) :
    net Z₀ T V b₀ ≤ net Z₀ Q U b₁ + budget q b M e +
      f₀ + f₁ + κ * (V.fee / v.place.weight) + Δ := by
  have := Cone.costs
  have := bose
  have := profiles
  have h : ∀ L : ScaledModel v κ, Nonempty (Exchange L T V Q U f₀ f₁ δ (budget q b M e)) :=
    fun L => ⟨⟨h₀ L,h₁ L,_,hδ L,P.compare L⟩⟩
  have hw := Shadow.compare Z₀ hk hT hQ hV hU h
  unfold net
  linarith only [hw,hΔ]

#print axioms Step.cold
end ErdosWoods.Comparison.Orders.Tree.Shadow
