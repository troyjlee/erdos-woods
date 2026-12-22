import SpectralShiftSubset

/-!
# Two-sided shift bounds on any selected subset of the alphabet

Use the upper bound on the complement to remove its share of the full secant.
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

variable [DecidableEq R] [DecidableEq L]

variable {V} {S y : ℝ} (htight : Tight β A₀ x hh Z G moduli symbol penalty H B t N u w S)
    (C : Config V symbol penalty H B n c)
    (hwin : C.Wins p V β A₀ x hh Z G moduli hb hH t N u w z E)

include hwin

omit [Nonempty m] in
theorem Wins.rise_le (hr : Function.Injective r) (hy : 0 ≤ y) (hy' : y ≤ H) :
    C.meanRead p b V β A₀ x hh Z G moduli r t N u z 1 (fun _ => y) ≤
      uniformPrice K (penalty ∘ r) y (meanResidual K penalty n w moduli) + Fintype.card α * E := by
  have hc : ∀ i, |column M A (symbol ∘ r) (penalty ∘ r) i| ≤ B := fun i => hb (r i)
  have h := Wins.restricted C p b V β A₀ x hh Z G moduli hb hH r
    (rise hc hy hy') hwin hr rfl rfl
  rw [score_rise] at h
  exact h

include htight

omit [Nonempty m] in
theorem Wins.le_rise (hr : Function.Injective r) (hy : 0 ≤ y) (hy' : y ≤ H)
    (ha : y ≤ ρ) (hρ : 0 < ρ) (hz : ρ ≤ z) (hu : z+y+ρ+n*H ≤ u) :
    uniformPrice K (penalty ∘ r) y (meanResidual K penalty n w moduli) -
        Fintype.card α * (E + 2*S*y/ρ) ≤
      C.meanRead p b V β A₀ x hh Z G moduli r t N u z 1 (fun _ => y) := by
  have he := Tight.lower p b β A₀ x hh Z G moduli hb hH htight C hy ha hρ hz hu
  rw [mul_sub,←uniformPrice_eq,uniformPrice_split r hr,shift_split (r:=r) (hr:=hr)] at he
  have hl := Wins.rise_le p b β A₀ x hh Z G moduli hb hH
    (fun i : rest r => i.val) C hwin Subtype.val_injective hy hy'
  simp only [Function.comp_def] at he hl ⊢
  linarith only [he,hl]

#print axioms Wins.le_rise

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
