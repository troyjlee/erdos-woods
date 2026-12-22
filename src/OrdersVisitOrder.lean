import OrdersClose

/-!
# Decreasing frequency order within each run
-/
set_option autoImplicit false
set_option maxHeartbeats 620000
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

variable (a : Fin n) (b : Fin c) (i : Fin (k+1))
  {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

theorem sort_desc {α B : Type} [LinearOrder B] [DecidableEq α] (F : Finset α)
    (f : α → B) (hf : Function.Injective f) :
    ∃ l : List α, l.Nodup ∧ l.toFinset = F ∧ l.Pairwise (fun x y => f y < f x) := by
  let := LinearOrder.lift' (fun x => OrderDual.toDual (f x))
    (OrderDual.toDual.injective.comp hf)
  let l := F.sort (· ≤ ·)
  refine ⟨l,F.sort_nodup _,?_,?_⟩
  · ext x; simp [l]
  · exact F.sortedLT_sort.pairwise

abbrev run (z : V.Group) :=
  ((V.tape z.1 z.2.1).R z.2.2.1).atIndex z.2.2.2

def item (z : V.Group) (w : (V.run z).ι) : V.Item :=
  ⟨z.1,z.2.1,.inr (some ⟨z.2.2.1,z.2.2.2,w⟩)⟩

def spot (a : Fin n) (z : V.Group) (w : (V.run z).ι) : V.Index n c :=
  V.aux a (V.item z w)

theorem item_tier (z : V.Group) (u : (V.run z).ι) :
    V.tier (V.event (V.spot (c:=c) a z u)) = z.2.2.1.val + 2 := rfl

theorem item_owner (z : V.Group) (u : (V.run z).ι) :
    V.owner (V.event (V.spot (c:=c) a z u)) = some z := rfl

theorem serial_spot (z : V.Group) :
    Function.Injective (fun u => V.scheme.pos (V.spot (c:=c) a z u)) := by
  intro x y h
  have eq : V.event (V.spot (c:=c) a z x) = V.event (V.spot a z y) := V.pos_inj h
  have ee : V.item z x = V.item z y := Sum.inr.inj (congrArg Prod.snd eq)
  simp only [item,Sigma.mk.injEq,Sum.inr.injEq,Option.some.injEq,heq_eq_eq] at ee
  exact ee.2.2.2.2

theorem visiting (z : V.Group) :
    ∃ l : List (V.run z).ι, l.Nodup ∧ l.toFinset = univ ∧
      l.Pairwise (fun x y => V.scheme.pos (V.spot (c:=c) a z y) <
        V.scheme.pos (V.spot (c:=c) a z x)) :=
  sort_desc _ _ (V.serial_spot a z)

def order (c : ℕ) (a : Fin n) (z : V.Group) := (V.visiting (c:=c) a z).choose

def part (c : ℕ) (a : Fin n) (β : Basis d ℤ (𝓞 K)) (z : V.Group) :=
  (V.run z).digits.visits β (V.run z).safe z.1 (V.spot (c:=c) a z) ∅ (V.order c a z)

theorem part_stable (z : V.Group) :
    Stable β (V.part c a β z) := by
  let := (V.run z).active
  obtain ⟨hn,hu,_⟩ := (V.visiting (c:=c) a z).choose_spec
  exact Sites.visits_stable (S:=(V.run z).digits) β _ _ _ (V.run z).prime hn hu

theorem part_ordered (z : V.Group) :
    (V.part c a β z).Pairwise V.scheme.before := by
  have h := (V.run z).digits.visits_map β (V.run z).safe z.1 (V.spot (c:=c) a z)
    (V.order c a z) ∅
  let rel (x y : Finset (V.Index n c)) := ∀ u ∈ x, ∀ v ∈ y, V.scheme.pos v < V.scheme.pos u
  apply (List.pairwise_map (l:=V.part c a β z) (f:=Operation.cells) (R:=rel)).mp
  rw [part,h,List.pairwise_map]
  exact ((V.visiting (c:=c) a z).choose_spec.2.2).imp
    (fun {x y} h u hu v hv => by
      rw [mem_singleton.mp hu,mem_singleton.mp hv]
      exact h)

#print axioms part_stable
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
