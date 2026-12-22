import SpectralReadSum

/-!
# No dependence on the candidate when the last letter is blank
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


theorem level_blank (a : Fin n) (b b' : Fin c) (i : Fin (k+1))
    (hi : ∀ j l, A j l i = ∅) : V.level a b i β = V.level a b' i β := by
  simp only [level,finish,close,spaces,hi,map_empty]

theorem path_blank (p : Track n c k) (a : Fin n) (b b' : Fin c) (i : Fin (k+1))
    (hi : ∀ j l, A j l i = ∅) :
    V.path β (p ++ [(a,b,i)]) = V.path β (p ++ [(a,b',i)]) := by
  rw [path_append,path_append,path_one,path_one,V.level_blank β a b b' i hi]

theorem press_path (p' : α → Track n c k) (h : ∀ i, V.path β (p i) = V.path β (p' i))
    (W : Matrix R α (𝓞 K)) (a : R → ℝ) :
    V.press β A₀ x p hh Z P t N u ℓ W a = V.press β A₀ x p' hh Z P t N u ℓ W a := by
  have hc : V.sources β x p = V.sources β x p' := by
    funext i
    simp only [sources,h]
  have hb : V.histories β p = V.histories β p' := by
    funext i
    simp only [histories,history,h]
  unfold press price
  rw [hc,hb]

#print axioms path_blank
#print axioms press_path
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
