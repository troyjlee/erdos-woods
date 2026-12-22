import SpectralBatchSetup

/-!
# Price increments for the original and blank readings at fixed prefix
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

variable {χ : Type} [DecidableEq R] (B₀ : PacketBatch K m dir χ (slices p α × R))
    (T : PanelTime K s χ) (z : ℝ) (ℓ : ℕ)

omit [Nonempty α] [Nonempty m] in
theorem outbound_price (hm : W.det ≠ 0) (ha : ∀ i, 0 ≤ a i) :
    G.C.cost (outbound (D.signal_typed p B₀.typed) W (D.prime p B₀ T z ℓ) (D.initial p z) a) =
      G.C.cost (B₀.assayAt T ℓ (D.runMatrix p W) (D.runDepth p z a)) := by
  rw [prime,prime_outbound _ _ _ _ hm ha,PacketBatch.assayAt,D.bill_posts]
  rfl

omit [Nonempty α] [Nonempty m] in
theorem raised_price {y : ℝ} (hy : 0 ≤ y) :
    G.C.cost (raised (D.signal_typed p B₀.typed) (D.prime p B₀ T z ℓ) (D.initial p z) y) =
      G.C.cost (B₀.assayAt T ℓ (D.runMatrix p 1) (D.runDepth p z (fun _ => y))) := by
  rw [prime,prime_raised _ _ _ hy,PacketBatch.assayAt]
  unfold raised
  congr 2
  exact (matrix_posts _ B₀.typed _ (fun _ _ _ => rfl)).symm

variable [Profiles]
omit [Nonempty α] [Nonempty m] in
theorem change_eq {t N u : ℝ} (ht : t ≤ N) :
    let B₀ := D.batch p b V β A₀ x r
    let T := times V hh Z t N u
    D.changeAt p b V β A₀ x hh Z G r t N u z ℓ W a =
      G.C.cost (B₀.assayAt T ℓ (D.runMatrix p W) (D.runDepth p z a)) -
        G.C.cost (D.prime p B₀ T z ℓ) := by
  dsimp only
  rw [changeAt,observed_eq,observed_eq,PacketBatch.press_eq _ _ _ _ _ _ ht,
    PacketBatch.press_eq _ _ _ _ _ _ ht,prime_eq]
  ring

#print axioms outbound_price
#print axioms raised_price
#print axioms change_eq

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
