import OrdersStageAccuracy

/-! # The exact debit budget for the independent input rows -/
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

variable {γ χ : Type} [Fintype γ]

omit [Nonempty m] in
theorem debit_sum (N : ℝ) (L : Steps K q s χ) (x : γ → Source K m dir) :
    A₀.debit N L x = ∑ i, A₀.debit N L (fun _ : Unit => x i) := by
  induction L generalizing x with
  | nil => simp [Method.debit]
  | cons P L ih =>
    simp only [Method.debit,Method.waste,sum_add_distrib]
    rw [ih]
    simp

def SmallSteps (N r : ℝ) : Prop :=
  ∀ i : Fin n → α, ∀ v : Track n c k, ∀ y : Turn n c k, (v ++ [y]).legal →
    A₀.debit N (V.path β [y]) (fun _ : Unit => Tree.Source.run (V.path β v) (x i)) ≤ r

variable {V β A₀ x}
omit [Nonempty m] [Fintype α] [DecidableEq α] in
theorem SmallSteps.group (hsmall : SmallSteps (c:=c) V β A₀ x N r)
    (f : γ → Fin n → α) (p : γ → Track n c k) (y : Turn n c k)
    (hleg : ∀ i, (p i ++ [y]).legal) :
    A₀.debit N (V.path β [y]) (V.sources β (fun i => x (f i)) p) ≤
      Fintype.card γ * r := by
  rw [debit_sum,←nsmul_eq_mul,←card_univ,←sum_const]
  exact sum_le_sum fun i _ => hsmall (f i) (p i) y (hleg i)

#print axioms SmallSteps.group
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
