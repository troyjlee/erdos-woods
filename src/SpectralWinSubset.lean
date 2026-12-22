import SpectralWinBlocks

/-!
# Every embedded set of selected letters inherits the stopping bound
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


abbrev rest (r : R → α) := {i : α // i ∉ Set.range r}

def complete (hr : Function.Injective r) : R ⊕ rest r ≃ α :=
  (Equiv.sumCongr (Equiv.ofInjective r hr) (Equiv.refl (rest r))).trans
    (Equiv.sumCompl (· ∈ Set.range r))

omit [DecidableEq R] [Fintype α] [Nonempty α] in
theorem complete_rule {Y : Type} {f : α → Y} {g : R → Y}
    (hr : Function.Injective r) (he : f ∘ r = g) :
    f = Sum.elim g (fun i : rest r => f i) ∘ (complete r hr).symm := by
  funext x
  obtain ⟨i,rfl⟩ := (complete r hr).surjective x
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  cases i with
  | inl j => exact congrFun he j
  | inr j => rfl

omit [Nonempty m] [Nonempty α] [Nonempty J] in
theorem meanRead_zero (t N u z : ℝ) :
    D.meanRead p b V β A₀ x hh Z G moduli r t N u z 1 0 = 0 := by
  simp [meanRead,readAt,changeAt]

include hwin

omit [Nonempty m] in
theorem Wins.restricted (hr : Function.Injective r) (hs : symbol ∘ r = s₁) (hp : penalty ∘ r = p₁) :
    D.meanRead p b V β A₀ x hh Z G moduli r t N u z F₁.op F₁.depth ≤
      F₁.score (meanResidual K penalty n w moduli) + Fintype.card α * E := by
  let T := Face.identity (P:=P)
    (symbol:=fun i : rest r => symbol i) (penalty:=fun i : rest r => penalty i)
    (fun i => hb i) hH
  have he := Wins.blocks D p b V β A₀ x hh Z G moduli hb hH F₁ T hwin (complete r hr)
    (complete_rule r hr hs) (complete_rule r hr hp)
  have hsc (v : ℝ) : T.score v = 0 := by simp [Face.score,T,Face.identity]
  rw [hsc,add_zero,show T.op = 1 from rfl,
    show T.depth = 0 from rfl,meanRead_zero,add_zero] at he
  exact he

#print axioms Wins.restricted

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
