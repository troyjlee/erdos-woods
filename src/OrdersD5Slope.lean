import OrdersD5Restrict
import SpectralTensorChart

/-! # Change in the tensor reference when the prefix modulus grows -/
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
theorem rate_drop (w z : ℝ) (hl : 0 < ℓ) (hξ : 0 < ξ) :
    density (D.rate h w ℓ) (D.depth h z) - density (D.rate h w (ℓ*ξ)) (D.depth h z) =
      (𝔼 i, D.depth h z i) * (finrank ℚ K * log ξ) := by
  unfold density
  rw [←expect_sub_distrib,expect_mul]
  apply expect_congr rfl
  intro i _
  simp only [rate,Tensor.profile,Nat.cast_mul,log_mul (by positivity : (ℓ:ℝ) ≠ 0)
    (by positivity : (ξ:ℝ) ≠ 0)]
  ring

include hb hH in
theorem pushed_average (z : ℝ) :
    let C := D.push p b (Face.identity hb hH)
    (𝔼 i, C.depth (p.val+1) z i) = 𝔼 a, D.initial p z a := by
  intro C
  rw [←Fintype.expect_equiv (chart p α) (fun i => C.depth (p.val+1) z (chart p α i))
    (C.depth (p.val+1) z) (fun _ => rfl),D.chart_depth]
  rw [←univ_product_univ,expect_product]
  refine expect_congr rfl fun _ _ => ?_
  simp only [runDepth,show (Face.identity (P:=P) hb hH).depth = fun _ => 0 from rfl,
    add_zero,expect_const univ_nonempty]

#print axioms pushed_average
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
