import OrdersSweepBands
import OrdersPartition

/-!
# Exact capacity for a partition into shifted blocks

Each cell carries the full set of embeddings at a common shift. The
capacity adds because the cells in the base period are disjoint.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {j : ℕ} {s : Jets.Slot p K} {g : Strip b}
open Finset
open scoped Classical

variable {A : Type} [Fintype A]

namespace Bands
variable (B : Bands p A)


theorem separated (g : Strip b) {a c : Option A} (h : a ≠ c) :
    Disjoint (B.slice a g) (B.slice c g) := by
  rw [Strip.disjoint_iff]
  intro r
  by_cases e : r ∈ B.piece a
  · exact Or.inr (B.slice_away (fun hc => h (B.unique e hc)) g)
  exact Or.inl (B.slice_away e g)

theorem grouped {U : Type} (S : Finset U) (f : U → Strip b) (Y : U → BProbe L I T.X)
    (hy : ∀ a ∈ S, Y a ≤ T.F I (f a)) :
    S.sup Y ≤ T.F I (S.sup f) :=
  Finset.sup_le fun a ha => (hy a ha).trans (T.F_mono I (Finset.le_sup ha))

theorem area_sum {U : Type} (S : Finset U) (f : U → Strip b)
    (hf : ∀ a ∈ S, ∀ c ∈ S, a ≠ c → Disjoint (f a) (f c)) :
    (S.sup f).area = ∑ a ∈ S, (f a).area := by
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    have sub := Finset.subset_insert a S
    have h := Jet.disjoint_sup (S:=S) (w:=f)
      (fun c hc => hf a (mem_insert_self ..) c (sub hc) (ne_of_mem_of_not_mem hc ha).symm)
    rw [Finset.sup_insert,Strip.area_sup h,Finset.sum_insert ha,
      ih (fun i h j g => hf i (sub h) j (sub g))]

theorem cap_sum {U : Type} (S : Finset U) (f : U → Strip b) (Y : U → BProbe L I T.X)
    (hf : ∀ a ∈ S, ∀ c ∈ S, a ≠ c → Disjoint (f a) (f c))
    (hy : ∀ a ∈ S, Y a ≤ T.F I (f a)) :
    (S.sup Y).cap = ∑ a ∈ S, (Y a).cap := by
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    have sub := Finset.subset_insert a S
    have h := Jet.disjoint_sup (S:=S) (w:=f)
      (fun c hc => hf a (mem_insert_self ..) c (sub hc) (ne_of_mem_of_not_mem hc ha).symm)
    have hY := fun c (hc : c ∈ S) => hy c (sub hc)
    rw [Finset.sup_insert,T.cap_split I h (hy a (mem_insert_self ..)) (grouped T I S f Y hY),
      Finset.sum_insert ha,ih (fun i h j g => hf i (sub h) j (sub g)) hY]

theorem area (g : Strip b) : ∑ a, (B.slice a g).area = g.area := by
  rw [←area_sum _ _ (fun _ _ _ _ h => B.separated g h),B.all_slices]

end Bands
end ErdosWoods.Comparison.Orders.Tree.Sweep
