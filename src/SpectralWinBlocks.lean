import SpectralReadSum
import SpectralFaceReindex
import SpectralFaceSum

/-!
# Localize the winning upper bounds to any subset of letters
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
   {s₁ : R → Fin (k+1)} {s₂ : L → Fin (k+1)} {p₁ : R → ℝ} {p₂ : L → ℝ}
   (F₁ : Face M A P s₁ p₁ H B) (F₂ : Face M A P s₂ p₂ H B)
   (hwin : D.Wins p V β A₀ x hh Z G moduli hb hH t N u w z E)

include hwin

omit [Nonempty m] in
theorem Wins.rename (e : R ≃ α) (hs : symbol = s₁ ∘ e.symm) (hp : penalty = p₁ ∘ e.symm) :
    D.meanRead p b V β A₀ x hh Z G moduli e t N u z F₁.op F₁.depth ≤
      F₁.score (meanResidual K penalty n w moduli) + Fintype.card α * E := by
  subst symbol penalty
  have he := Wins.upper D p b (F₁.reindex e.symm) V β A₀ x hh Z G moduli hb hH hwin
  have hsc (v : ℝ) : (F₁.reindex e.symm).score v = F₁.score v :=
    e.symm.sum_comp (fun i => F₁.depth i * (v + F₁.profit i))
  have hr := D.meanRead_reindex p b V β A₀ x hh Z G moduli e F₁.op F₁.depth t N u z e.symm
  rw [show (⇑e ∘ ⇑e.symm) = id by ext i;simp] at hr
  rw [hr]
  rw [hsc] at he
  exact he

omit [Nonempty m] in
theorem Wins.blocks (e : R ⊕ L ≃ α)
    (hs : symbol = (Sum.elim s₁ s₂) ∘ e.symm)
    (hp : penalty = (Sum.elim p₁ p₂) ∘ e.symm) :
    D.meanRead p b V β A₀ x hh Z G moduli (fun i => e (.inl i)) t N u z F₁.op F₁.depth +
      D.meanRead p b V β A₀ x hh Z G moduli (fun i => e (.inr i)) t N u z F₂.op F₂.depth ≤
      (F₁.score (meanResidual K penalty n w moduli) +
        F₂.score (meanResidual K penalty n w moduli)) + Fintype.card α * E := by
  have he := Wins.rename D p b V β A₀ x hh Z G moduli hb hH (F₁.sum F₂) hwin e hs hp
  have hsc (v : ℝ) : (F₁.sum F₂).score v = F₁.score v + F₂.score v := by
    rw [Face.score,Fintype.sum_sum_type]
    rfl
  rw [←meanRead_sum]
  rw [hsc] at he
  exact he

#print axioms Wins.blocks

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
