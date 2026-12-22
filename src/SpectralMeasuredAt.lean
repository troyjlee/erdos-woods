import SpectralDoubleChange
import SpectralNormalizedBill

/-!
# The arguments of the measured comparison in the chosen program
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

variable {n G h : ℕ} {a : Fin n} {pick : Fin n → Fin (G^2)}
    {row : Fin n → α} {d : Fin (G^2)}

namespace Instructions
variable (D : Instructions M A P symbol penalty H B n (G^2))
    (h : ℕ) (p : Fin n) (b : Fin (G^2)) (F : Face M A P symbol penalty H B)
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
    {U g : ℝ} (Z : V.Display n (G^2) U g) (Sys : System K)
    {t N u : ℝ} {j : ℕ} {E : ℝ}
variable [Nonempty α]
    {J : Type} [Fintype J] [Nonempty J]
    (moduli : J → ℕ) {A₁ ρ : ℝ}
    (hb : ∀ i, |column M A symbol penalty i| ≤ B) (hH : 0 ≤ H)

variable {R L : Type} [Fintype R] [Fintype L]
  (r : R → α) (W : Matrix R R (𝓞 K)) (a : R → ℝ)

open Polar

open ErdosWoods.Comparison.Orders.Metric
variable (r' : R → α) (z : ℝ) (ℓ : ℕ) [Profiles]
  (ht : t ≤ N) [LinearOrder R]
variable {Y : Auxiliary.Pool R G}
    (place : (Fin (G^2) × L) ↪ (V.Spot n (G^2) × Gal(K/ℚ)))
    (hmesh : V.Clear U) (lengths : L → ℝ)
    (req : L → R → ℕ) {q₀ : L → R ≃ R} {D₀ : L → Matrix R R (𝓞 K)}
    {S : R → ℝ} {θ : ℝ}
    (D₁ : ∀ b : Fin (G^2), Opposite W S req q₀ D₀ a H θ G (fun i => (Y.Q (b,i)).val))


abbrev AuxiliaryAt (Y : Auxiliary.Pool R G) (t N u : ℝ) (j : ℕ) :=
  let B₀ := D.batch p b V β A₀ x r'
  AuxiliaryRows I Y (V.clock.site none) place (Z.folded hmesh)
    (Equiv.refl _) lengths (D.initial p z) H j ℓ
    (D.runMatrix p (1 : Matrix R R (𝓞 K))) B₀.waves
    (D.prime p B₀ (times V hh Z t N u) z ℓ)

def CurrentAt (t N u : ℝ) :=
  ∀ b, let B₀ := D.batch p b V β A₀ x r
       Polar.Current place (Z.folded hmesh) req I (D.initial p z) H b
         (D.signal p B₀.waves) (D.prime p B₀ (times V hh Z t N u) z ℓ)

variable (b₀ : Fin (G^2)) (blank : ∀ i j l, A j l (symbol (r' i)) = ∅)
include blank ht

omit [Nonempty α] [Nonempty m] in
theorem aux_change (y : ℝ) (hy : 0 ≤ y) :
    let B₀ := D.batch p b₀ V β A₀ x r'
    let L := D.prime p B₀ (times V hh Z t N u) z ℓ
    D.changeAt p b V β A₀ x hh Z Sys r' t N u z ℓ 1 (fun _ => y) =
      Sys.C.cost (raised (D.signal_typed p B₀.typed) L (D.initial p z) y) - Sys.C.cost L := by
  rw [raised_change (ht:=ht) (hy:=hy),D.batch_blank p b V β A₀ x r' blank b₀]

omit [Nonempty α] [Nonempty m] in
theorem paired_change (U : Matrix R R (𝓞 K)) (ha : ∀ i, a i ≤ H) :
    let X := D.batch p b V β A₀ x r
    let Y := D.batch p b₀ V β A₀ x r'
    let T := times V hh Z t N u
    let L := D.prime p X T z ℓ
    let L' := D.prime p Y T z ℓ
    D.changeAt p b V β A₀ x hh Z Sys (Sum.elim r' r) t N u z ℓ
      (Paired.extend (U*W)) (Paired.depth a H) =
      Sys.C.cost (reverseTest (D.signal_typed p X.typed) (D.signal_typed p Y.typed)
        W U L L' (D.initial p z) a H) - (Sys.C.cost L + Sys.C.cost L') := by
  rw [reverse_change (ht:=ht) (ha:=ha),D.batch_blank p b V β A₀ x r' blank b₀]

#print axioms aux_change
#print axioms paired_change

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
