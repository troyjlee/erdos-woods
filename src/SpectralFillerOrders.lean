import SpectralFillers

/-!
# The additional filler orders require only identity pivots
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
open Schedule OAI.NumberTheory.Transcendence.Arith Sweep.Bands
variable {q : ℕ} {δ : ℝ}
    (D : Instructions M A P symbol penalty H B n c) (p : Fin n) (b : Fin c)
    {R : Type} [Fintype R] (r : R → α)
variable (V : Palette q M A δ) {U g : ℝ} (Z : V.Display n c U g) (hmesh : V.Clear U)

omit [Fintype R] in
theorem target_le_source (x : V.Spot n c) (hx : x.1 = p) (l : Gal(K/ℚ))
    (i j : slices p α × R) :
    D.auxiliaryTarget p b r V x l i ≤ D.auxiliarySource p b r V x l j := by
  rw [D.target_new p b r V x hx]
  rcases x with ⟨i,x|x⟩ <;> simp_all [auxiliarySource,demand]

omit [Fintype R] in
theorem target_limit {j : ℕ} (hj : 1 ≤ j) (hm : Fintype.card s.Leaf ≤ j) :
    ∀ x l i, D.auxiliaryTarget p b r V x l i ≤ j := by
  apply V.demand_le hj
  intro a _ I g i
  split
  · exact Nat.zero_le _
  · exact ((D.face a).credit_le I g _).trans hm

omit [Fintype R] in
theorem source_limit {j : ℕ} (hj : 1 ≤ j) (hm : Fintype.card s.Leaf ≤ j) :
    ∀ x l i, D.auxiliarySource p b r V x l i ≤ j := by
  apply V.demand_le hj
  exact fun _ _ _ _ _ => (card_le_univ _).trans hm

variable [LinearOrder R] {z : ℝ}
theorem AuxiliaryBasis.filled
    (C : Config V symbol penalty H B n c) (T : C.AuxiliaryBasis p r z) :
    Pivots (V.clock.site none).resPrime (C.runMatrix p 1) T.past
      (C.auxiliarySource p b r V) (C.auxiliaryTarget p b r V) := by
  intro x l i hi
  by_cases hx : x.1 = p
  · refine ⟨0,1,one_ne_zero,?_,fun _ _ => rfl,fun j hj => ?_⟩
    · simpa only [map_one,Int.cast_one,abs_one] using
        (show (1:ℝ) < (V.clock.site none).resPrime.val by
          exact_mod_cast (V.clock.site none).resPrime.property.one_lt)
    exact (not_lt.mpr (C.target_le_source p b r V x hx l i j) hj).elim
  rw [C.target_previous p b r V x hx] at hi
  simp only [C.target_previous p b r V x hx,C.source_previous p b r V x hx]
  exact T.pivots x l i hi

#print axioms AuxiliaryBasis.filled

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
