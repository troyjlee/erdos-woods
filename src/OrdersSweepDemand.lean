import OrdersSweepSpots

/-! # Predicted and delivered orders from a set of stages -/
set_option autoImplicit false
set_option maxHeartbeats 950000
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
variable {U₀ : Finset (Fin n)} {pick : Fin n → Fin c}
    {η : ℝ} {I : Sector} {dir : Direction η s I} {α m : Type} [Fintype α] [Fintype m]
    {X : Type} [Fintype X] [Nonempty X] {E : Env X}
    {d : Type} [Fintype d] {β : Basis d ℤ (𝓞 K)}
    {xx : α → Raw K m E dir} {p : α → Track n c k}
    {hh : 0 ≤ ε} {bb : V.Clear H}
    {S : Test K E} {Z : V.Display n c H g} {u : ℝ}
    {sym : α → Fin n → Fin (k+1)}
    {cost : Fin n → ι → Gal(K/ℚ) → α → ℕ}

def demand (U₀ : Finset (Fin n)) (pick : Fin n → Fin c)
    (cost : Fin n → ι → Gal(K/ℚ) → α → ℕ) (z : V.Spot n c) (l : Gal(K/ℚ)) (i : α) :=
  if z.1 ∈ U₀ then z.2.elim
    (fun x => if pick z.1 = x.1 then cost z.1 x.2 l i else 0)
    (fun w => if w.2.1 = l then 1 else 0)
  else 0

def load (A : Pattern K s k ι) (sym : α → Fin n → Fin (k+1))
    (a : Fin n) (y : ι) (l : Gal(K/ℚ)) (i : α) :=
  (markedLeaves A (sym i a) l y).card

theorem provided
    (h : Pitch η) (hpad : 2*s.height*η ≤ ε) (hu : 0 ≤ u) (ht : 3^s.height * u ≤ t)
    (hT : V.rawTest β xx p Z hh t ≤ S)
    {R : α → Circuit K m E dir} {M₀ : α → s.Leaf → m → m → 𝓞 K}
    (hc : ∀ j, (xx j).Uses (M₀ j) (R j)) (hb : ∀ j, (R j).background t ≤ S)
    (hleg : ∀ j a, a ∈ U₀ → (a,pick a,sym j a) ∈ p j) (k' : m) :
    (Z.folded bb).Provided (V.demand U₀ pick (load A sym)) I u S
      (fun w j => (R j).out k' w) := by
  intro κ hk z l i r hr hn
  rw [Z.show_spot bb]
  rcases z with ⟨a,⟨b,y⟩|z⟩
  · by_cases ha : a ∈ U₀
    · by_cases hh' : pick a = b
      · subst b
        exact V.core_delivery a (pick a) (sym i a) β xx p Z hh (τ:=l) (y:=y)
          h hk hpad hu ht hT (hc i) (hb i) (hleg i a ha)
          (by simpa [demand,ha,load] using hn) k'
      · simp [demand,ha,hh'] at hn; omega
    · simp [demand,ha] at hn; omega
  · by_cases ha : a ∈ U₀
    · by_cases hh' : z.2.1 = l
      · subst l
        have he : r = 1 := by
          simp [demand,ha] at hn
          omega
        rw [he]
        exact V.filler_delivery a (pick a) (sym i a) β xx p Z hh h hk hpad hu ht hT
          (hc i) (hb i) (hleg i a ha) z k'
      · simp [demand,ha,hh'] at hn; omega
    · simp [demand,ha] at hn; omega

#print axioms provided
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
