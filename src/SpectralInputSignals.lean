import SpectralMatrixPosts
import SpectralOfferBlocks
import SpectralBlankRead

/-!
# Initial signals after all the previously selected factors
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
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
    {m : Type} [Fintype m]
    (A₀ : Method β m s) (x : (Fin n → α) → Source K m dir)
    {ε : ℝ} (hh : 0 ≤ ε)
    {U g : ℝ} (Z : V.Display n c U g) (G : System K)
    {t N u : ℝ} {j : ℕ} {r E : ℝ}
variable
    {J : Type} [Fintype J] [Nonempty J]
    (moduli : J → ℕ) {A₁ ρ : ℝ}
    (hb : ∀ i, |column M A symbol penalty i| ≤ B) (hH : 0 ≤ H)

variable {R L : Type} [Fintype R] [Fintype L]
  (r : R → α) (W : Matrix R R (𝓞 K)) (a : R → ℝ)

open Polar Matrix
variable [DecidableEq R] {X : Type} [Fintype X] [Nonempty X] {E₀ : Env X}
  {y : m → X → (slices p α × R) → 𝓞 K}
  (hy : ∀ k j, E₀.Typed I (fun x => y k x j))

def signal (y : m → X → (slices p α × R) → 𝓞 K) :=
  Polar.block (Equiv.refl _) (D.runMatrix p (1 : Matrix R R (𝓞 K))) y

omit [Fintype X] [Nonempty X] [Fintype m] in
theorem signal_apply (a : slices p α) (k₀ : m) (i : R) (x : X) :
    D.signal p y a k₀ i x = ∑ b, D.context p a b * y k₀ x (b,i) := by
  simp [signal,Polar.block,form,mulVec,dotProduct,runMatrix,Fintype.sum_prod_type,Matrix.one_apply]

omit [Fintype X] [Nonempty X] [Fintype m] in
theorem form_run (a : slices p α) (k₀ : m) (i : R) :
    form (D.runMatrix p W) (y k₀) (a,i) = applyRows W (D.signal p y a k₀) i := by
  funext x
  simp only [form,runMatrix,mulVec,dotProduct,of_apply,Fintype.sum_prod_type,applyRows,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,signal_apply,Finset.mul_sum]
  rw [sum_comm]
  simp only [mul_assoc]

include hy
omit [Fintype X] [Nonempty X] [Fintype m] in
theorem signal_typed (a : slices p α) (k₀ : m) (i : R) : E₀.Typed I (D.signal p y a k₀ i) :=
  form_typed (hy k₀)

omit [Fintype X] [Nonempty X] in
theorem bill_posts (z : ℝ) :
    matrixBill (D.runMatrix p W) y hy (D.runDepth p z a) =
      posts (fun j k => applyRows_typed (D.signal_typed p hy j k) W) (D.initial p z) a :=
  matrix_posts _ hy _ (D.form_run p W)

#print axioms bill_posts

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
