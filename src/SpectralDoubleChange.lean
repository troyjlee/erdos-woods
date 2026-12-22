import SpectralSingleChange

/-!
# Coupling the selected letters gives the reverse and mixed test increments
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open Real Finset NumberField Module
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] {K : Type} [Field K] [NumberField K]
    {s : Shape} {k : ℕ} {M : Mesh ι} {A : Pattern K s k ι}
    {α : Type} [Fintype α] [DecidableEq α] {P : Nat.Primes}
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H B : ℝ}

variable {n c h : ℕ} {a : Fin n} {pick : Fin n → Fin c}
    {row : Fin n → α} {d : Fin c}

namespace Instructions
variable (D : Instructions M A P symbol penalty H B n c)
    (h : ℕ) (p : Fin n) (b : Fin c) (F : Face M A P symbol penalty H B)
variable {w z : ℝ} {ℓ : ℕ}

open Schedule OAI.NumberTheory.Transcendence.Arith
variable {q : ℕ} {δ : ℝ} (V : Palette q M A δ)
    {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

open OAI.NumberTheory.Beal.Cone WindowPrice ProbeCalculus Discount Filter
open Sweep.Bands
variable {η : ℝ} {I : Sector} {dir : Direction η s I}
    {m : Type} [Fintype m] [Nonempty m]
    (A₀ : Method β m s) (x : (Fin n → α) → Source K m dir)
    {ε : ℝ} (hh : 0 ≤ ε)
    {U g : ℝ} (Z : V.Display n c U g) (G : System K)
    {t N u : ℝ} {j : ℕ} {r E : ℝ}
variable [Nonempty α]
    {J : Type} [Fintype J] [Nonempty J]
    (moduli : J → ℕ) {A₁ ρ : ℝ}
    (hb : ∀ i, |column M A symbol penalty i| ≤ B) (hH : 0 ≤ H)

variable {R L : Type} [Fintype R] [Fintype L]
  (r : R → α) (W : Matrix R R (𝓞 K)) (a : R → ℝ)

open Polar

open ErdosWoods.Comparison.Orders.Metric
variable (r' : R → α) (z : ℝ) (ℓ : ℕ) [Profiles]
  (ht : t ≤ N)

variable [LinearOrder R]
include ht

omit [Nonempty α] [Nonempty m] in
theorem reverse_change (U : Matrix R R (𝓞 K)) (ha : ∀ i, a i ≤ H) :
    let X := D.batch p b V β A₀ x r
    let Y := D.batch p b V β A₀ x r'
    let T := times V hh Z t N u
    let L := D.prime p X T z ℓ
    let L' := D.prime p Y T z ℓ
    D.changeAt p b V β A₀ x hh Z G (Sum.elim r' r) t N u z ℓ
      (Paired.extend (U*W)) (Paired.depth a H) =
      G.C.cost (reverseTest (D.signal_typed p X.typed) (D.signal_typed p Y.typed)
        W U L L' (D.initial p z) a H) - (G.C.cost L + G.C.cost L') := by
  intro X Y T L L'
  rw [change_eq (ht:=ht),joint_price (e:=Equiv.sumComm R R),
    joint_prime (e:=Equiv.sumComm R R)]
  exact congrArg (· - (G.C.cost L + G.C.cost L'))
    (recover_reverse (D.signal_typed p X.typed) (D.signal_typed p Y.typed)
      W U (D.initial p z) G (X.prior T ℓ) (Y.prior T ℓ) ha)

omit [Nonempty α] [Nonempty m] in
theorem mixed_change (hm : W.det = 1) (ha : ∀ i, 0 ≤ a i) :
    let X := D.batch p b V β A₀ x r
    let Y := D.batch p b V β A₀ x r'
    let T := times V hh Z t N u
    let L := D.prime p X T z ℓ
    let L' := D.prime p Y T z ℓ
    D.changeAt p b V β A₀ x hh Z G (Sum.elim r r') t N u z ℓ
      (Mixed.extend W) (Mixed.depth a) =
      G.C.cost (mixedTest (D.signal_typed p X.typed) (D.signal_typed p Y.typed)
        W L L' (D.initial p z) a) - (G.C.cost L + G.C.cost L') := by
  intro X Y T L L'
  rw [change_eq (ht:=ht),joint_price (e:=Equiv.refl _),joint_prime (e:=Equiv.refl _)]
  exact congrArg (· - (G.C.cost L + G.C.cost L'))
    (recover_mixed (D.signal_typed p X.typed) (D.signal_typed p Y.typed)
      W (D.initial p z) G (X.prior T ℓ) (Y.prior T ℓ) hm ha)

#print axioms reverse_change
#print axioms mixed_change

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
