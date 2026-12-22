import OrdersLeafSource

/-!
# Two-sided zero-scale price of an unmarked packet

Subtract the cost of the register background. The digit supply
loss and the casting loss are displayed separately. No independence
or saturation assumption on the integral circuit remains.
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

omit [NumberField K] [Finite X] [Nonempty X] in
theorem background_taps (C : Circuit K b A q) (H : ℝ) : (C.background H).Taps := by
  induction C with
  | leaf => simp [Test.Taps,background,record]
  | fork _ _ _ _ _ h₁ h₂ => simp [Test.Taps,background,record] at h₁ h₂ ⊢; exact ⟨h₁,h₂⟩

def changeAt (C : Circuit K b A q) (P : TestPrice K) (H t : ℝ) :=
  P.cost (C.background H + C.literal t) - P.cost (C.background H)

theorem quote (C : Circuit K b A q) (P : TestPrice K) (H t : ℝ) (Z : ScaledModel v 0)
    (hz : Z.testPrice.SameTaps P) :
    Asymptotic.const Z.U (C.changeAt P H t) =
     ((C.background H).read Z ⊔ (C.literal t).read Z).cost - ((C.background H).read Z).cost := by
  have := Cone.costs
  have := bose
  have := profiles
  have h₀ := C.background_taps H
  have h₁ : (C.background H + C.literal t).Taps := by
    simp [Test.Taps, literal] at h₀ ⊢
    exact h₀
  unfold changeAt
  rw [← hz h₁,← hz h₀,map_sub,Z.const_testPrice,Z.const_testPrice,Test.read_add]

namespace Code
variable (D : Code β m₀ U s g)
variable {C : Circuit K b ((alphabet U q).prod B) q}
variable (hc : Prepared C D.data β m₀ R ℓ h)
include hc

theorem credit (L : ScaledModel v κ) (hs : s.height ≤ m) (ht : 0 ≤ H) :
    ((C.background H).read L).cost + Asymptotic.const L.U (H*Deck.Wires.capacity U I) ≤
    (((C.background H).read L) ⊔ (D.encoding hc).wires.tap L.series H).cost +
      Asymptotic.const L.U (gates s * tariff b d H R ℓ) := by
  obtain ⟨p,hp⟩ := hc.uniform L ht
  rw [D.read_letters hc,← letters_cost q U L hs ht]
  exact hp.credit _

theorem unmarked (P : WindowPrice.System K) (hs : s.height ≤ m) (p : U.Budget η M t H) :
    let z := H+Deck.bias m M t
    let cost := C.changeAt P.C z t
    let overhead := gates s * tariff b d z R ℓ
    (t-3*Deck.lag m η M t)*Deck.Wires.capacity U I -
      4*(overhead+Deck.Wires.waste U η I t) ≤ cost ∧ cost ≤ t*Deck.Wires.capacity U I := by
  obtain ⟨Z,hz⟩ := P.C_transfer'.nonempty
  have h₀ := le_mul_of_one_le_left p.ht
    (one_le_pow₀ (n:=m) (show (1:ℝ) ≤ 3 by norm_num))
  have ht := add_nonneg (p.ht.trans (h₀.trans p.segre)) (p.ht.trans p.basic.2.1)
  have est := (D.encoding hc).raw_bound P Z hz hs p (D.credit hc Z hs ht)
  dsimp only
  rw [← Asymptotic.const_le (u:=Z.U),C.quote _ _ _ Z hz]
  constructor
  · exact est.1
  · exact Asymptotic.const_le.mp ((le_of_eq (C.quote _ _ _ Z hz)).trans est.2)

#print axioms unmarked
end Code
end Circuit
end ErdosWoods.Comparison.Orders.Tree
