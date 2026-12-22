import OrdersStartingBand

/-!
# An integral packet for a given residue code

One finite context meets the price bound at every permissible depth,
as well as the uniform change-of-variables and amplitude bounds.
-/


set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount
open scoped Classical Matrix

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u : ℝ} {S T : Test K A} {τ : Gal(K/ℚ)} {D : Band}

open Filter
variable {G : Type} [CommRing G] [Finite G]
variable {v : FinPlace K} {L : ScaledModel v κ}
variable {W : World L.series} {w : Signal W X}

namespace Circuit
variable {C : Circuit K b A q}

variable {m : ℕ} {V : Type} [Fintype V] {U : Deck V m}
variable {H M ε : ℝ}

open Real (exp log)
variable {d : Type} [Fintype d] {β : Module.Basis d ℤ (𝓞 K)}
variable {h ℓ R R₁ R₂ : ℝ} {m₀ : b → b → b → 𝓞 K}
variable {a : Angle} {l r : Shape} {q₁ : Direction η l a.left} {q₂ : Direction η r a.right}

variable {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y}
variable {g : s.Leaf → ℝ}

theorem Code.packet (D : Code β m₀ U s g) (q : Direction η s I) (hg : ∀ j, 0 ≤ g j)
    (hm : Growth β m₀ h) (hℓ : 0 ≤ ℓ) (hs : s.height ≤ m) :
    let R := runLength s g h ℓ
    ∃ (Y : Type) (_ : Finite Y) (_ : Nonempty Y) (B : Env Y)
      (C : Circuit K b ((alphabet U q).prod B) q),
      Prepared C D.data β m₀ R ℓ R ∧
      ∀ (P : WindowPrice.System K) {M t H : ℝ}, U.Budget η M t H →
      let z := H+Deck.bias m M t
      let cost := C.changeAt P.C z t
      let overhead := gates s * tariff b d z R ℓ
      (t-3*Deck.lag m η M t)*Deck.Wires.capacity U I -
        4*(overhead+Deck.Wires.waste U η I t) ≤ cost ∧ cost ≤ t*Deck.Wires.capacity U I := by
  obtain ⟨Y,_,_,B,C,hc⟩ := prepare q D.data g (D.data_typed q) hg
    (fun j x => D.size j (fun v => x v j)) hm hℓ le_rfl
  exact ⟨Y,inferInstance,inferInstance,B,C,hc,fun P _ _ _ hp => D.unmarked hc P hs hp⟩

#print axioms Code.packet
end Circuit
end ErdosWoods.Comparison.Orders.Tree
