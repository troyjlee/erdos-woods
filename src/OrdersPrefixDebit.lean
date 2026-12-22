import OrdersPrefixPrice

/-!
# Mixed-depth calibration in cold prices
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


def mixed (C : Circuit K b A q) (P : TestPrice K) (d : ℕ) (H t u : ℝ) :=
  P.cost (C.background H + C.bothTaps d t u) - P.cost (C.background H)

theorem mixed_quote (C : Circuit K b A q) (P : TestPrice K) (d : ℕ) (H t u : ℝ)
    (Z : ScaledModel v 0) (hz : Z.testPrice.SameTaps P) :
    Asymptotic.const Z.U (C.mixed P d H t u) =
      ((C.background H).read Z ⊔ (C.bothTaps d t u).read Z).cost -
        ((C.background H).read Z).cost := by
  have := Cone.costs
  have := bose
  have := profiles
  have h₀ := C.background_taps H
  have h₁ : (C.background H + C.bothTaps d t u).Taps := by
    simp [Test.Taps, bothTaps, frontTap, literal] at h₀ ⊢
    exact h₀
  unfold mixed
  rw [← hz h₁,← hz h₀,map_sub,Z.const_testPrice,Z.const_testPrice,Test.read_add]

namespace Code
variable (D : Code β m₀ U s g)
variable {C : Circuit K b ((alphabet U q).prod B) q}

theorem lower (hc : Prepared C D.data β m₀ R ℓ h) (P : WindowPrice.System K)
    (hs : s.height ≤ m) (p : U.Budget η M t H)
    {n : ℕ} [NeZero n] (hn : (D.encoding hc).Includes n) (hu : u ≤ t) :
    let z := H+Deck.bias m M t
    let cost := C.mixed P.C n z t u
    let overhead := gates s * tariff b d z R ℓ
    (u-3*Deck.lag m η M t)*Deck.Wires.capacity U I + (t-u)*headRate I K b n -
      4*(overhead+Deck.Wires.waste U η I t) ≤ cost := by
  obtain ⟨Z,hz⟩ := P.C_transfer'.nonempty
  have h₀ := le_mul_of_one_le_left p.ht
    (one_le_pow₀ (n:=m) (show (1:ℝ) ≤ 3 by norm_num))
  have ht := add_nonneg (p.ht.trans (h₀.trans p.segre)) (p.ht.trans p.basic.2.1)
  have est := (D.encoding hc).paired P Z hz hs p hn hu (D.credit hc Z hs ht)
  dsimp only
  rw [← Asymptotic.const_le (u:=Z.U),C.mixed_quote _ _ _ _ _ Z hz]
  exact est

#print axioms lower
end Code
end Circuit
end ErdosWoods.Comparison.Orders.Tree
