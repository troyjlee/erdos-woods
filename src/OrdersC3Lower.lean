import OrdersArmBudget

/-!
# The raw lower bound through the actual finite-field inequality

Separate uniformizer rings, possibly with different lengths, are
handled jointly. The inputs need only be determined by their combined
independent digits. The bound is applied over an arbitrary paid-for
background in the limit system.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open Filter OAI.NumberTheory.Beal Cone ProbeCalculus
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {I : Sector} {H c z d t h b d₀ d₁ d₂ b₀ b₁ b₂ : ℝ}
variable {V : Type} [Fintype V]

variable {s : Shape} {m : ℕ} {η : ℝ}
variable {q : Direction η s I} {hs : s.height ≤ m}

namespace Deck
variable (U : Deck V m)

namespace Wires
variable {U} (g : Wires U q A)


def capacity (U : Deck V m) (I : Sector) : ℝ :=
  ∑ v, I.mass * U.n v * Real.log (Nat.card (U.F v))

def waste (U : Deck V m) (η : ℝ) (I : Sector) (t : ℝ) : ℝ :=
  ∑ v, Batch.allowance m η t I.mass (Nat.card (U.F v)) (U.n v)

variable {R S : Reading L A} {ε K : ℝ}

theorem estimate (sat : Segre.Saturated L) (hs : s.height ≤ m) (p : U.Budget η K t H)
    (hit : g.Projected R (H+bias m K t))
    (keys : R.cost + Asymptotic.const u ((H+bias m K t)*capacity U I) ≤
      (R ⊔ g.tap L (H+bias m K t)).cost + Asymptotic.const u ε)
    (out : ∀ (W : World L) (w : Signal W X), W.Sees R w → W.Sees S w →
      ∀ v, W.At (up t) (fun i y => g.out v (w i y))) :
    Asymptotic.const u ((t-3*lag m η K t)*capacity U I - 4*(ε+waste U η I t)) ≤
    (R ⊔ S).cost - R.cost := by
  have est := (g.raw L H hs).lower (δ:=fun v =>
      Batch.allowance m η t I.mass (Nat.card (U.F v)) (U.n v))
    (U:=S) (ε:=ε) (g.tether R hs p.ok) (p.span L q hs) p.basic.2.2.2
    (fun v => Batch.raw_deficit (F:=U.F v) sat p.pitch (U.k v) m q hs p.ht p.segre)
    (g.attached _ p.ok hit) (g.decodes p.ok keys) out
  rw [add_sub_cancel_left] at est
  exact est

open NumberField OAI.NumberTheory.Transcendence.Arith

theorem raw_bound {E : Type} [Field E] [NumberField E] {v : FinPlace E}
    (P : WindowPrice.System E) (Z : ScaledModel v 0) (same : Z.testPrice.SameTaps P.C)
    (R S : Reading Z.series A) (hs : s.height ≤ m) (p : U.Budget η K t H)
    (hit : g.Projected R (H+bias m K t))
    (keys : R.cost + Asymptotic.const Z.U ((H+bias m K t)*capacity U I) ≤
      (R ⊔ g.tap Z.series (H+bias m K t)).cost + Asymptotic.const Z.U ε)
    (out : ∀ (W : World Z.series) (w : Signal W X), W.Sees R w → W.Sees S w →
      ∀ v, W.At (up t) (fun i y => g.out v (w i y))) :
    Asymptotic.const Z.U ((t-3*lag m η K t)*capacity U I - 4*(ε+waste U η I t)) ≤
    (R ⊔ S).cost - R.cost := by
  have := Cone.costs
  have := bose
  have := profiles
  have := Degree.segreTheory
  exact g.estimate (Segre.saturated P Z same) hs p hit keys out

#print axioms raw_bound
end Wires
end Deck
end ErdosWoods.Comparison.Orders.Tree
