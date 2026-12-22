import OrdersD5Slope

/-! # Exact increment of the error in the full tensor -/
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


include hb hH in
theorem friction_eq (t N u w z : ℝ) (hl : 0 < ℓ) (hξ : 0 < ξ) :
    let C := D.push p b (Face.identity hb hH)
    D.friction p b V β A₀ x hh Z G id t N u z ℓ ξ =
      (Fintype.card m * I.mass * Fintype.card (Fin n → α)) *
      (C.deviation (p.val+1) β A₀ x hh Z G t N u w z ℓ -
        C.deviation (p.val+1) β A₀ x hh Z G t N u w z (ℓ*ξ)) := by
  intro C
  have hprice (M₀ : ℕ) : C.deviation (p.val+1) β A₀ x hh Z G t N u w z M₀ =
      D.observed p b V β A₀ x hh Z G id t N u z M₀ 1 0 /
        (Fintype.card m * I.mass * Fintype.card (Fin n → α)) -
        finrank ℚ K * (u*log M₀) - density (C.rate (p.val+1) w M₀) (C.depth (p.val+1) z) :=
    congrArg (fun y => y - density (C.rate (p.val+1) w M₀) (C.depth (p.val+1) z))
      (D.chart_price p b (Face.identity hb hH) V β A₀ x hh Z G t N u z M₀)

  have hrate := C.rate_drop (p.val+1) w z hl hξ
  rw [D.pushed_average p b hb hH] at hrate
  have hz₁ : 0 < (Fintype.card m:ℝ) := by exact_mod_cast Fintype.card_pos
  have hz₂ : 0 < (Fintype.card (Fin n → α):ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : (Fintype.card m * I.mass * Fintype.card (Fin n → α)) ≠ 0 :=
    (mul_pos (mul_pos hz₁ I.mass_pos) hz₂).ne'
  rw [friction,Fintype.card_congr (chart p α),lengthRate,hprice,hprice,
    sub_eq_iff_eq_add.mp hrate,Nat.cast_mul,log_mul (by positivity) (by positivity)]
  simp only [mul_sub]
  simp only [mul_div_cancel₀ _ hc]
  ring

#print axioms friction_eq
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
