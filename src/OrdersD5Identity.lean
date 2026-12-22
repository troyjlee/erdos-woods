import SpectralBatchSetup
import OrdersD5Increment

/-! # An identity at the selected level leaves an invertible tensor block -/
set_option autoImplicit false
set_option maxHeartbeats 900000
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
    {t N u : ℝ} {j : ℕ} {lower r E : ℝ}
variable [Nonempty α]
    {J : Type} [Fintype J] [Nonempty J]
    (moduli : J → ℕ) {A₁ ρ : ℝ}
    (hb : ∀ i, |column M A symbol penalty i| ≤ B) (hH : 0 ≤ H)

variable {R : Type} [Fintype R] (r₀ : R → α)

variable [DecidableEq R] {ξ : ℕ}


omit [Nonempty α] in
theorem run_inverse (R : Type) [Fintype R] [DecidableEq R] :
    ∃ W, W * D.runMatrix p (1 : Matrix R R (𝓞 K)) = 1 := by
  choose C hc using D.inverse p.val
  let N := Tensor.box (fun a : {a // a ≠ p} => C a)
  have hm : N * D.context p = 1 :=
    Tensor.inverse (fun a : {a // a ≠ p} => C a) (fun a => D.op p.val a)
      (by intro a; rw [hc])
  refine ⟨Matrix.of fun i j => (1 : Matrix R R (𝓞 K)) i.2 j.2 * N i.1 j.1, ?_⟩
  apply Matrix.ext
  rintro ⟨a,i⟩ ⟨b,j⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst j
    simpa [Matrix.mul_apply,runMatrix,Matrix.one_apply] using congrArg (fun M => M a b) hm
  · simp [runMatrix,Matrix.one_apply,hij]

#print axioms run_inverse
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
