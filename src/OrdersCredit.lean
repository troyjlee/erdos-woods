import OrdersCoupleCost

/-!
# Quantitative input credit of integral gates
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


variable {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y}
variable {a : Angle} {l r : Shape} {q₁ : Direction η l a.left} {q₂ : Direction η r a.right}
variable {p : Y → X}

open SectorTap
variable {d : Type} [Finite d] {β : Module.Basis d ℤ (𝓞 K)} {r₀ : b → ℝ}
variable {x : Circuit K b A q₁} {y : Circuit K b B q₂}
variable {m₀ : b → b → b → 𝓞 K} {ha : a.η = η}

variable {R ℓ : ℝ}

def credit (C : Circuit K b A q) (L : ScaledModel v κ) (H : ℝ) :=
  (C.funded L H).cost - ((C.background H).read L).cost

theorem combine (ha : a.η = η) (L : ScaledModel v κ)
    (ht : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hr : ∀ j, 0 ≤ r₀ j) (hub : ∀ j, r₀ j ≤ R)
    (hx : ∀ z j i, |(β.equivFun (target x y m₀ z j) i : ℝ)| ≤ Real.exp (r₀ j)) :
    x.credit L H + y.credit L H -
      Asymptotic.const L.U (Shadow.charge b d (Jets.output a) H R ℓ) ≤
      (couple ha x y m₀ β (Shadow.wide r₀ ℓ)).credit L H := by
  have hu := Shadow.upper (c:=Jets.output a)
    (pair ((x.background H).read L) ((y.background H).read L)) β ht hR hℓ
    (target_typed x y m₀) hr hub hx
  have hd := (Shadow.lower (c:=Jets.output a)
    (pair (x.funded L H) (y.funded L H)) β ht (target_typed x y m₀)).trans
      (Read.cost_mono (couple_funded (ha:=ha) (r₀:=Shadow.wide r₀ ℓ) L))
  unfold pair at hu hd
  rw [Read.cost_prod,map_add] at hu
  rw [Read.cost_prod] at hd
  unfold credit
  rw [couple_background]
  refine le_trans ?_ (sub_le_sub hd hu)
  exact le_of_eq (by abel)

theorem leaf_credit {I : Sector} {hm : I.mass = η^2/100}
    (L : ScaledModel v κ) (z : b → X → 𝓞 K)
    (tz : ∀ i, (Env.atom I X).Typed I (z i))
    (inj : Function.Injective (fun x i => z i x)) (ht : 0 ≤ H) :
    (.leaf (hm:=hm) z tz : Circuit K b (Env.atom I X) (.leaf I hm)).credit L H =
    Asymptotic.const L.U (I.mass*H*Real.log (Nat.card X)) := by
  unfold credit funded
  simp only [background,read_record,bot_sup_eq,Read.cost_bot,sub_zero]
  let D := Shadow.total L.series (Env.atom I X) H
  have he : (.leaf z tz : Circuit K b (Env.atom I X) (.leaf I hm)).source L H = D := by
    apply le_antisymm
    · exact Read.le_iff.mpr fun W w h =>
        World.sees_tap.mpr ⟨h.assigns,(World.sees_tap.mp h).2.map fun _ x (_ : Unit) i => z i x⟩
    · refine Read.le_iff.mpr fun W w h => World.sees_tap.mpr ⟨h.assigns,
        (World.sees_tap.mp h).2.of_factors (.of_forall fun _ _ _ he => ?_)⟩
      exact inj (congrFun he ())
  rw [he]
  exact Shadow.total_cost L.series (.full I) X ht

#print axioms combine
end Circuit
end ErdosWoods.Comparison.Orders.Tree
