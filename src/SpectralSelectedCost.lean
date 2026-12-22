import SpectralWinInterval

/-!
# Uniform guarantees of a selected level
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


/-- All prices are averaged over the prefix index, then summed over active letters. -/
structure SelectedCost (M : Mesh ι) (A : Pattern K s k ι) (P : Nat.Primes)
    (symbol : α → Fin (k+1)) (penalty : α → ℝ) (H B v error : ℝ) where
  value : {R : Type} → [Fintype R] → [DecidableEq R] →
    (R → α) → Matrix R R (𝓞 K) → (R → ℝ) → ℝ
  bound : ∀ {R : Type} [Fintype R] [DecidableEq R] (r : R → α), Function.Injective r →
    ∀ (F : Face M A P (symbol ∘ r) (penalty ∘ r) H B),
      value r F.op F.depth ≤ F.score v + error
  shift : ∀ {R : Type} [Fintype R] [DecidableEq R] (r : R → α), Function.Injective r →
    (∀ i, penalty (r i) = 0) → ∀ y, 0 ≤ y → y ≤ H →
      |value r 1 (fun _ => y) - y * Fintype.card R * v| ≤ error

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



def tolerance (α : Type) [Fintype α] (H E S ρ : ℝ) :=
  Fintype.card α * (E + 2*S*H/ρ)

variable (hS : 0 ≤ S) (ha : H ≤ ρ) (hρ : 0 < ρ) (hz : ρ ≤ z)
  (hu : z+H+ρ+n*H ≤ u)

def selected : SelectedCost M A (V.clock.site none).resPrime symbol penalty H B
    (meanResidual K penalty n w moduli) (tolerance α H E S ρ) := by
  have hl : Fintype.card α * E ≤ tolerance α H E S ρ := by
    unfold tolerance
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨fun r => C.meanRead p b V β A₀ x hh Z G moduli r t N u z,?_,?_⟩
  · intro R _ _ r hr F
    exact (Wins.restricted C p b V β A₀ x hh Z G moduli hb hH r F hwin hr rfl rfl).trans
      (add_le_add le_rfl hl)
  intro R _ _ r hr hzero y hy hy'
  have he := Wins.le_rise p b β A₀ x hh Z G moduli hb hH r htight C hwin hr hy hy'
    (hy'.trans ha) hρ hz (by linarith only [hu,hy'])
  have ht := Wins.rise_le p b β A₀ x hh Z G moduli hb hH r C hwin hr hy hy'
  have hc : Fintype.card α * (E + 2*S*y/ρ) ≤ tolerance α H E S ρ := by
    unfold tolerance
    gcongr
  simp only [uniformPrice,Function.comp_apply,hzero,mul_zero,sub_zero,sum_const,card_univ,
    nsmul_eq_mul] at ht he
  exact abs_le.mpr ⟨by linarith only [he,hc],by linarith only [ht,hl]⟩

#print axioms selected

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
