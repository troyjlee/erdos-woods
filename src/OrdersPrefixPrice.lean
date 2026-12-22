import OrdersPrefixRead

/-!
# Calibrated lower bound for a mixed-depth raw packet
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

open Filter Profile ScaledModel Width
variable {v : FinPlace K} {L : ScaledModel v κ}
  {W : World L.series} {w : Signal W X}

open Real
variable {m M : ℕ} {V : Type} [Fintype V] {U : Deck V m}
variable {C : Circuit K b A q}

namespace Circuit
variable {H N ε : ℝ}

variable {e : C.Encoding U}

def headRate (I : Sector) (K b : Type) [Field K] [NumberField K] [Fintype b] (M : ℕ) :=
  I.mass * Fintype.card b * Module.finrank ℚ K * log M

theorem prefix_rate (I : Sector) (K b : Type) [Field K] [NumberField K] [Fintype b]
    (M : ℕ) [NeZero M] :
    I.mass * log (Nat.card (b → ModO K M)) = headRate I K b M := by
  rw [Nat.card_fun,ModO.card,Nat.card_eq_fintype_card,Nat.cast_pow,log_pow,Nat.cast_pow,
    log_pow,headRate]
  ring

theorem Encoding.remaining [NeZero M] (Z : ScaledModel v κ) (hp : e.Includes M)
    (htu : u ≤ t) :
    (Read.tap (up t) (fun _ => e.all ∘ C.bundle) : Reading Z.series A).UB
      ((C.bothTaps M t u).read Z)
      (Asymptotic.const Z.U ((t-u)*(Deck.Wires.capacity U I - headRate I K b M))) := by
  rw [both_read]
  refine (Fiber.increment C.typed_bundle htu hp onto).weaken (Asymptotic.const_le.mpr ?_)
  rw [mul_comm I.mass,mul_assoc,mul_sub I.mass,prefix_rate]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (U.cap I) le_rfl) (sub_nonneg.mpr htu)

theorem Encoding.paired (P : WindowPrice.System K) (Z : ScaledModel v 0)
    (same : Z.testPrice.SameTaps P.C) (hs : s.height ≤ m) (p : U.Budget η N t H)
    [NeZero M] (hp : e.Includes M) (htu : u ≤ t)
    (input : let d := H+Deck.bias m N t
      ((C.background d).read Z).cost +
        Asymptotic.const Z.U (d * Deck.Wires.capacity U I) ≤
      (((C.background d).read Z) ⊔ e.wires.tap Z.series d).cost + Asymptotic.const Z.U ε) :
    let B := (C.background (H+Deck.bias m N t)).read Z
    Asymptotic.const Z.U ((u-3*Deck.lag m η N t)*Deck.Wires.capacity U I +
      (t-u)*headRate I K b M - 4*(ε+Deck.Wires.waste U η I t)) ≤
      (B ⊔ (C.bothTaps M t u).read Z).cost - B.cost := by
  let S : Reading Z.series A := Read.tap (up t) (fun _ => e.all ∘ C.bundle)
  let B := (C.background (H+Deck.bias m N t)).read Z
  have a := e.wires.raw_bound P Z same B S hs p e.projects input
    (fun _ _ _ hx v => World.at_pi.mp (World.sees_tap.mp hx).2 v)
  have h := ((Encoding.remaining Z hp htu).sup_left B).cost
  rw [show (u-3*Deck.lag m η N t)*Deck.Wires.capacity U I +
      (t-u)*headRate I K b M - 4*(ε+Deck.Wires.waste U η I t) =
      ((t-3*Deck.lag m η N t)*Deck.Wires.capacity U I -
        4*(ε+Deck.Wires.waste U η I t)) -
        (t-u)*(Deck.Wires.capacity U I - headRate I K b M) by ring, map_sub]
  refine (sub_le_sub a (le_refl _)).trans ?_
  rw [sub_right_comm]
  exact sub_le_sub (sub_le_iff_le_add.mpr h) le_rfl

#print axioms Encoding.paired
end Circuit
end ErdosWoods.Comparison.Orders.Tree
