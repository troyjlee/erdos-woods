import SpectralAuxiliaryBasis

/-!
# The contribution of the selected level's filler positions

Include the fillers at the selected coordinate in both the source and the
target. The marked part of this coordinate is empty.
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

def auxiliarySource :=
  V.demand (active n (p.val+1)) (Function.update D.pick p b)
    (fun l I g (i : slices p α × R) =>
      Palette.multiplicity A symbol I g (insertAt p r i l))

def auxiliaryTarget :=
  V.demand (active n (p.val+1)) (Function.update D.pick p b)
    (fun l I g (i : slices p α × R) =>
      if l = p then 0 else D.credit l I g (insertAt p r i l))

theorem more_active : active n (p.val+1) = insert p (active n p.val) := by
  ext i
  simp only [mem_active,mem_insert]
  omega

omit [Fintype R] in
theorem target_new (x : V.Spot n c) (hx : x.1 = p) (l : Gal(K/ℚ)) (o : slices p α × R) :
    D.auxiliaryTarget p b r V x l o =
      x.2.elim (fun _ => 0) (fun z => if z.2.1 = l then 1 else 0) := by
  rcases x with ⟨i,x|x⟩ <;> simp_all [auxiliaryTarget,demand]

omit [Fintype R] in
theorem target_previous (x : V.Spot n c) (hx : x.1 ≠ p) (l : Gal(K/ℚ)) (o : slices p α × R) :
    D.auxiliaryTarget p b r V x l o =
      D.auxDemand p (V:=V) (Equiv.refl _) r x l o := by
  simp only [auxiliaryTarget,auxDemand,demand,more_active,mem_insert,hx,false_or,
    Function.update_of_ne hx,ite_false]
  rfl

omit [Fintype R] in
theorem source_previous (x : V.Spot n c) (hx : x.1 ≠ p) (l : Gal(K/ℚ)) (o : slices p α × R) :
    D.auxiliarySource p b r V x l o = D.previousDemand p V r x l o := by
  simp only [auxiliarySource,previousDemand,demand,more_active,mem_insert,hx,false_or,
    Function.update_of_ne hx]

#print axioms target_previous

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
