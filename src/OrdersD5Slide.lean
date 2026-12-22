import OrdersD5Defect

/-! # Averaging an endpoint difference along an interval of moduli -/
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


theorem shifted_average {K d : ℕ} (D : ℕ → ℝ) {S : ℝ}
    (h : ∀ i < K+d, |D i| ≤ S) :
    (𝔼 i : Fin K, (D i.val - D (i.val+d))) ≤ (2*S*d)/K := by
  have hl : ∑ i ∈ range d, D i ≤ d*S := by
    simpa [nsmul_eq_mul] using sum_le_sum (s:=range d) fun i hi =>
      (abs_le.mp (h i (by have := mem_range.mp hi; omega))).2
  have hr : d*(-S) ≤ ∑ i ∈ range d, D (K+i) := by
    simpa [nsmul_eq_mul] using sum_le_sum (s:=range d) fun i hi =>
      (abs_le.mp (h (K+i) (Nat.add_lt_add_left (mem_range.mp hi) K))).1
  have he := sum_range_add D K d
  rw [Nat.add_comm K d,sum_range_add] at he
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [Finset.sum_sub_distrib,Fin.sum_univ_eq_sum_range]
  simp_rw [Nat.add_comm _ d]
  rw [Fin.sum_univ_eq_sum_range (fun i => D (d+i))]
  linarith only [he,hl,hr]

#print axioms shifted_average
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
