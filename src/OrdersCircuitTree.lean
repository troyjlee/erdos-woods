import OrdersCircuitUpper
import OrdersDeckUpper

/-!
# Integral-tree form of the raw bound

This is the two-sided estimate for a literal tap at scale zero.
It is compatible with extra costs in the background. The only
independence condition concerns one simultaneous reading of the
input digits.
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


def keys (C : Circuit K b A q) (U : Deck V m) (φ : ∀ v, b → 𝓞 K →+ U.D v)
    (v : V) (j : s.Leaf) (x : X) : U.digits v j :=
  U.seed v j (reduce (φ v) (C.terminal j) x)

structure Encoding (C : Circuit K b A q) (U : Deck V m) where
  φ : ∀ v, b → 𝓞 K →+ U.D v
  computes : ∀ v, C.Checks (φ v)
  reads : ∀ j x y, (∀ v, C.keys U φ v j x = C.keys U φ v j y) →
    ∀ i, C.terminal j i x = C.terminal j i y

namespace Encoding
variable (e : Encoding C U)

def wires : U.Wires q A where
  leaf v j := reduce (e.φ v) (C.terminal j)
  out v := reduce (e.φ v) C.out
  typed v j := reduce_typed (e.φ v) (C.terminal_typed j)
  recover j x y h v := by
    unfold reduce
    exact Finset.sum_congr rfl fun i _ => congrArg (e.φ v i) (e.reads j x y h i)

omit [Fintype V] in
theorem projects :
    e.wires.Projected ((C.background H).read L) H :=
  fun _ _ h v => C.evaluate (e.φ v) (e.computes v) h

omit [Fintype V] in
theorem input (h : W.Sees (e.wires.tap L.series t) w) (j : s.Leaf) (i : b) :
    W.At (up t) (fun k y => C.terminal j i (w k y)) := by
  apply (World.sees_tap.mp h).2.of_factors
  exact Eventually.of_forall fun _ _ _ h => e.reads j _ _ (fun v => congrFun (congrFun h v) j) i

include e in
theorem at_most (hs : s.height ≤ m) (ht : 0 ≤ t) (hh : t ≤ H) :
    (((C.background H).read L) ⊔ (C.literal t).read L).cost -
      ((C.background H).read L).cost ≤
      Asymptotic.const L.U (t*Deck.Wires.capacity U I) := by
  have a : (C.background H).read L ⊔ (C.literal t).read L ≤
      (C.background H).read L ⊔ e.wires.tap L.series t := by
    refine sup_le le_sup_left (Read.le_iff.mpr fun W w h => ?_)
    obtain ⟨hw,hl⟩ := World.sees_sup.mp h
    exact C.upper ht hh hw (e.input hl)
  have he := ((e.wires.bill hs ht).sup_left ((C.background H).read L)).cost
  rw [sup_bot_eq,add_comm] at he
  exact sub_le_iff_le_add.mpr ((Read.cost_mono a).trans he)

theorem raw_bound (P : WindowPrice.System K) (Z : ScaledModel v 0)
    (same : Z.testPrice.SameTaps P.C) (hs : s.height ≤ m) (p : U.Budget η M t H)
    (input : let d := H+Deck.bias m M t
      ((C.background d).read Z).cost +
        Asymptotic.const Z.U (d * Deck.Wires.capacity U I) ≤
      (((C.background d).read Z) ⊔ e.wires.tap Z.series d).cost + Asymptotic.const Z.U ε) :
    let B := (C.background (H+Deck.bias m M t)).read Z
    let charge := (B ⊔ (C.literal t).read Z).cost - B.cost
    Asymptotic.const Z.U ((t-3*Deck.lag m η M t)*Deck.Wires.capacity U I -
      4*(ε+Deck.Wires.waste U η I t)) ≤ charge ∧
    charge ≤ Asymptotic.const Z.U (t*Deck.Wires.capacity U I) := by
  constructor
  · exact e.wires.raw_bound P Z same _ _ hs p e.projects input
      (fun _ _ _ h v => C.reduce_literal (e.φ v) h)
  · have ht := le_mul_of_one_le_left p.ht
      (one_le_pow₀ (n:=m) (show (1:ℝ) ≤ 3 by norm_num))
    exact e.at_most hs p.ht ((ht.trans p.segre).trans
      (le_add_of_nonneg_right (p.ht.trans p.basic.2.1)))

#print axioms raw_bound
end Encoding
end Circuit
end ErdosWoods.Comparison.Orders.Tree
