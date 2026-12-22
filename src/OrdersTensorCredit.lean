import OrdersTensorPivots
import OrdersSweepWeight

/-! # Prefix access at every selected band, including the common fillers -/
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

variable {Y R : Fin n → Type} [∀ a, Fintype (R a)] [∀ a, Fintype (Y a)]
    {W : ∀ a, Matrix (R a) (Y a) (𝓞 K)}
    {micro : ∀ a, ι → Gal(K/ℚ) → Y a → ℕ}
    {credit : ∀ a, ι → Gal(K/ℚ) → R a → ℕ}
    {pred : ∀ a, R a → Finset (R a)} {idx : ∀ a, R a → ℕ}

def perFactor {α : Fin n → Type} (f : ∀ a, ι → Gal(K/ℚ) → α a → ℕ) (a : Fin n) (z : ι)
    (l : Gal(K/ℚ)) (i : ∀ a, α a) := f a z l (i a)

omit [Fintype α] in
theorem demand_le {j : ℕ} (h : 1 ≤ j)
    (ht : ∀ a ∈ U₀, ∀ z l i, cost a z l i ≤ j) (b : V.Spot n c) (l : Gal(K/ℚ)) (i : α) :
    V.demand U₀ pick cost b l i ≤ j := by
  rcases b with ⟨a,⟨y,z⟩|x⟩ <;> simp only [demand,Sum.elim_inl,Sum.elim_inr] <;>
    split_ifs with ha hb
  all_goals first | exact ht a ha _ _ _ | exact Nat.zero_le _ | exact h

omit [∀ a, Fintype (Y a)] in
theorem demand_pivots
    (hp : ∀ a i j, j ∈ pred a i → idx a j < idx a i)
    (hs : ∀ a ∈ U₀, ∀ z l, Tensor.Witness (V.clock.site none).resPrime
      (W a) (pred a) (micro a z l) (credit a z l)) :
    Bands.Pivots (V.clock.site none).resPrime (Tensor.box W) (Tensor.past pred)
      (V.demand U₀ pick (perFactor micro)) (V.demand U₀ pick (perFactor credit)) := by
  intro b l j hj
  rcases b with ⟨a,⟨y,z⟩|x⟩
  · have ha : a ∈ U₀ := by by_contra hm; simp [demand,hm] at hj
    have hb : pick a = y := by by_contra hm; simp [demand,ha,hm] at hj
    simp only [demand,ha,hb,perFactor,ite_true,Sum.elim_inl] at hj ⊢
    exact Tensor.lift_pivot hp (hs a ha z l) j hj
  · refine ⟨0,1,one_ne_zero,?_,fun _ _ => rfl,?_⟩
    · simpa using (show (1:ℝ) < (V.clock.site none).resPrime.val by
        exact_mod_cast (V.clock.site none).resPrime.property.one_lt)
    · intro y h
      exact (lt_irrefl _ h).elim

#print axioms demand_pivots
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
