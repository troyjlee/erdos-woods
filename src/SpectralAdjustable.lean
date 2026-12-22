import SpectralDecouple

/-!
# Scale lists of auxiliary readings together at a common floor
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus Filter Finset
open scoped Classical
open Sweep (see)
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {Y : Type} [Fintype Y] [Nonempty Y] {B : Env Y} {T : Reading L B}
  {J : Type} [Fintype J] {P Q : ℝ → Reading L B}

structure Adjustable (T : Reading L B) (P : ℝ → Reading L B) : Prop where
  floor : P 0 ≤ T
  between : ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1,
    ∀ t ∈ Set.Icc (0:ℝ) 1, Read.Interp t (P a) (P b) (P ((1-t)*a+t*b))

namespace Adjustable

theorem both (p : Adjustable T P) (q : Adjustable T Q) :
    Adjustable T (fun a => P a ⊔ Q a) :=
  ⟨sup_le p.floor q.floor,fun a ha b hb t ht =>
    (p.between a ha b hb t ht).sup (q.between a ha b hb t ht)⟩

omit [Fintype J] in
theorem list (s : Finset J) (R : J → ℝ → Reading L B)
    (h : ∀ i ∈ s, Adjustable T (R i)) :
    Adjustable T (fun a => s.sup fun i => R i a) :=
  ⟨Finset.sup_le fun i hi => (h i hi).floor,fun a ha b hb t ht =>
    Read.interp_finset_sup fun i hi => (h i hi).between a ha b hb t ht⟩

theorem literal {Z : Type} {r : Y → Z} {t δ : ℝ}
    (hb : see L B t r ≤ T) :
    Adjustable T (fun a => see L B (t+a*δ) r) := by
  refine ⟨by simpa,fun a _ b _ x _ => ?_⟩
  exact see_interp L r (by ring)

def joinedList (T : Reading L B) (R : J → ℝ → Reading L B) (x : J → ℝ) :=
  T ⊔ univ.sup fun i => R i (x i)

theorem convex (R : J → ℝ → Reading L B) (h : ∀ i, Adjustable T (R i)) :
    ConvexOn ℝ (Set.Icc (0:J → ℝ) 1) (fun x => (joinedList T R x).cost) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a t ha ht hsum
  have ht' : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht,by linarith⟩
  obtain rfl : a = 1-t := by linarith
  apply Read.Interp.cost _ ht'
  exact (Read.interp_refl _ T).sup (Read.interp_finset_sup fun i _ =>
    (h i).between _ ⟨hx.1 i,hx.2 i⟩ _ ⟨hy.1 i,hy.2 i⟩ t ht')

#print axioms convex
end Adjustable

end ErdosWoods.Comparison.Orders.Tree.Polar
