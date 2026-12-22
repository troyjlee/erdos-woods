import SpectralBatchPrior

/-!
# Fix the source and the book of marks on one block at the selected level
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

def batch (r : R → α) : PacketBatch K m dir (V.Index n c) (slices p α × R) :=
  let y := V.sources β (fun i => x (insertAt p r i)) (D.itinerary p b r)
  { src := y
    impl := fun i => A₀.plan (y i)
    book := V.histories β (D.itinerary p b r) }

def times (t N u : ℝ) : PanelTime K s (V.Index n c) :=
  ⟨V.scheme,Z.timeAt,ε,hh,u,t,N⟩

omit [Nonempty α] [Nonempty m] in
theorem observed_eq (t N u z : ℝ) (ℓ : ℕ) :
    D.observed p b V β A₀ x hh Z G r t N u z ℓ W a =
      (D.batch p b V β A₀ x r).press (times V hh Z t N u) ℓ G
        (D.runMatrix p W) (D.runDepth p z a) := rfl

variable {χ : Type} [DecidableEq R] (B₀ : PacketBatch K m dir χ (slices p α × R))
    (T : PanelTime K s χ)

def prime (z : ℝ) (ℓ : ℕ) :=
  primeTest (D.signal_typed p B₀.typed) (B₀.prior T ℓ) (D.initial p z)

omit [Nonempty α] [Nonempty m] in
theorem prime_pure (z : ℝ) (ℓ : ℕ) :
    (D.prime p B₀ T z ℓ).Pure :=
  pure_prime _ (B₀.prior_pure T ℓ)

omit [Nonempty α] [Nonempty m] in
theorem prime_eq (z : ℝ) (ℓ : ℕ) :
    D.prime p B₀ T z ℓ = B₀.assayAt T ℓ (D.runMatrix p 1) (D.runDepth p z 0) := by
  unfold prime primeTest PacketBatch.assayAt
  rw [D.bill_posts]
  have ho (a : slices p α) (k : m) :
      applyRows (1 : Matrix R R (𝓞 K)) (D.signal p B₀.waves a k) = D.signal p B₀.waves a k := by
    funext i
    simp [applyRows,Matrix.one_apply,ite_smul]
  simp only [posts,ho]

#print axioms observed_eq
#print axioms prime_eq

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
