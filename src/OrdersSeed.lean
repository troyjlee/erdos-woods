import OrdersCalibrate

/-!
# Compiling the shaped starting alphabet

The packet compiler accepts the alphabet used in the residue-power
construction. Its initial mixed charge is consequently the lower
estimate already established for that construction.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Residue
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical Matrix
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {a b d m n D : ℕ}
  {L : Low K D} {s : Tree.Shape}
variable {ι : Type} [Fintype ι] (β : Basis ι ℤ (𝓞 K))
open Real (exp log)
open scoped BigOperators
variable {B C ε : ℝ}
open Rig
namespace Family

variable (R : Rig L v) (F : Family v D b d s m) (a : ℕ) (ha : 0 < a)
variable {t : ℝ}
open Circuit WindowPrice ProbeCalculus Cone
variable {η c ℓ : ℝ} {I : Cone.Sector} {q : Direction η s I}
  {Y : Type} [Finite Y] [Nonempty Y] {A : Env Y}

def seed (q : Direction η s I) : Tree.Source K (Fin b) q where
  X := Circuit.Letters (R.deck (F.widths a ha) m) s
  env := alphabet (R.deck (F.widths a ha) m) q
  signal := {
    val j i x := F.signal β R a ha j (fun v => x v j) i
    typed j i := by
      intro x y h
      have e : (fun v => x v j) = (fun v => y v j) := funext fun v => h v j le_rfl
      exact congrArg (fun z => F.signal β R a ha j z i) e
  }

def compiler (hℓ : 0 ≤ ℓ) : Method β (Fin b) s where
  matrix j i k := (F.matrix j).M i k
  table := Digit.twist R.δ
  h := 2*log b + scale β R.δ
  ℓ := ℓ
  growth := twist_growth β R.δ F.hb
  pad := hℓ

theorem seed_inputs (q : Direction η s I) (hℓ : 0 ≤ ℓ)
    (hf : F.Good B C ε) (hc : Converts β c) :
    (F.seed β R a ha q).signal.inputs (F.compiler β R hℓ).matrix =
      (F.code β R a ha hf hc).data := by
  funext j i x
  simp only [Raw.inputs,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

theorem seed_lower (q : Direction η s I) (hℓ : 0 ≤ ℓ)
    (hf : F.Good B C ε) (hc : Converts β c) (hm : s.height ≤ m)
    (P : WindowPrice.System K) {M H u : ℝ}
    (hU : (R.deck (F.widths a ha) m).Budget η M t H)
    (hu : u ≤ t) (hn : n ∣ D^(2^m*a)) :
    let U := R.deck (F.widths a ha) m
    let d' := H+Deck.bias m M t
    let seed₀ := F.seed β R a ha q
    let A₀ := F.compiler β R hℓ
    let w := width (v:=v) (m:=m) (D:=D) a
    I.mass*b*finrank ℚ K * ((u-3*Deck.lag m η M t)*w + (t-u)*log n) -
      4*(A₀.loss seed₀ d'+Deck.Wires.waste U η I t) ≤
        (A₀.plan seed₀).C.mixed P.C n d' t u := by
  have hp := ((F.compiler β R hℓ).spec (F.seed β R a ha q)).prep
  rw [F.seed_inputs β R a ha q hℓ hf hc] at hp
  exact F.mixed_lower β R a ha hf hc hm hp P hU hu hn

#print axioms seed_lower
end Family
end ErdosWoods.Comparison.Orders.Tree.Residue
