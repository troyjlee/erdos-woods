import OrdersGroupPrice

/-!
# Reindex the variables and rows of a family of readings
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Tiling
open Real Finset OAI.NumberTheory.Beal
open scoped Classical

variable {ε δ L C t w x y : ℝ} {F : Finset Band}


variable {ι J : Type} [Fintype ι]
    {M : Mesh ι} {U : Finset ι} {Z : J → Band} {W : Finset J}

open NumberField Module
open OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D q k : ℕ}
  {P : Fin (k+1) → Finset ι} {r : Fin (k+1) → ℝ}



variable {s : Shape}


namespace Palette
variable {A : Pattern K s k ι} (V : Palette D M A δ)

variable {n c : ℕ}
variable {H g : ℝ}

open Schedule Width


open Sweep

open Cone WindowPrice Discount

open Implementation Shadow ProbeCalculus
variable {η : ℝ} {I : Sector} {dir : Direction η s I} {α m : Type} [Fintype α] [Fintype m]
    {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K)) (A₀ : Method β m s)
    {R : Type} [Fintype R] (x : α → Source K m dir)
    (p : α → Track n c k) (hh : 0 ≤ ε)
    (Z : V.Display n c H g) (P : System K)
    (t N u : ℝ) (ℓ : ℕ)


variable {γ ν : Type} [Fintype γ] [Fintype ν]
    (f : γ ≃ α) (r : ν ≃ R)
    {M₀ : Matrix R α (𝓞 K)} {B : Matrix ν γ (𝓞 K)}
    {d₁ : R → ℝ}

theorem press_submatrix (hs : M₀.submatrix r f = B) :
    V.press β A₀ x p hh Z P t N u ℓ M₀ d₁ =
      V.press β A₀ (fun j => x (f j)) (fun j => p (f j))
        hh Z P t N u ℓ B (fun i => d₁ (r i)) := by
  let F : Unit × γ ≃ α := (Equiv.punitProd γ).trans f
  let R' : Unit × ν ≃ R := (Equiv.punitProd ν).trans r
  have hl : Split F R' M₀ (fun _ => B) := by
    subst B
    exact ⟨fun _ _ _ => rfl,fun z z' _ _ hz => (hz (Subsingleton.elim z' z)).elim⟩
  rw [press_split _ _ _ _ _ _ _ _ _ _ _ _ F R' hl,Fintype.sum_unique]
  rfl

#print axioms press_submatrix
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
