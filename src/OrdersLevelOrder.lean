import OrdersPart

/-!
# A complete level is executed from higher to lower frequencies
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

def extras : Finset V.Group :=
  univ.sigma fun _ => univ.sigma fun _ => (Ladder.extra i).sigma fun _ => univ

theorem in_extras (z : V.Group) : z ∈ V.extras i ↔ i.val ≤ z.2.2.1.val := by
  simp only [extras,mem_sigma,mem_univ,true_and,and_true,Ladder.extra,mem_filter]
  change i.val < z.2.2.1.val+1 ↔ _
  omega

def priority (z : V.Group) : ℕ ×ₗ ℕ := toLex (z.2.2.1.val,serial (some z))

theorem priority_inj : Function.Injective V.priority := by
  intro x y h
  exact Option.some.inj (serial_inj (congrArg (fun z => (ofLex z).2) h))

theorem ordering :
    ∃ l : List V.Group, l.Nodup ∧ l.toFinset = V.extras i ∧
      l.Pairwise (fun x y => V.priority y < V.priority x) :=
  sort_desc _ _ V.priority_inj

def runs := (V.ordering i).choose

def movements : Steps K D s (V.Index n c) :=
  (V.runs i).flatMap (V.part c a β)

def level := V.movements (c:=c) a i β ++ [V.finish a b i β]

theorem order_different {z w : V.Group} {P Q : Operation K D s (V.Index n c)}
    (h : V.priority w < V.priority z) (hP : P ∈ V.part c a β z)
    (hQ : Q ∈ V.part c a β w) :
    V.scheme.before P Q := by
  intro x hx y hy
  obtain ⟨u,rfl⟩ := (V.member a β z).mp ⟨P,hP,hx⟩
  obtain ⟨v,rfl⟩ := (V.member a β w).mp ⟨Q,hQ,hy⟩
  change V.position (V.event (V.spot (c:=c) a w v)) <
    V.position (V.event (V.spot (c:=c) a z u))
  rw [priority,priority,Prod.Lex.lt_iff] at h
  rcases h with h|⟨h,h'⟩
  · exact V.second rfl (Nat.add_lt_add_right h 2)
  · exact V.third rfl (congrArg (·+2) h) h'

theorem movements_ordered :
    (V.movements (c:=c) a i β).Pairwise V.scheme.before := by
  rw [movements,List.pairwise_flatMap]
  exact ⟨fun z _ => V.part_ordered a β z,
    (V.ordering i).choose_spec.2.2.imp
      (fun _h _ hP _ hQ => V.order_different a β _h hP hQ)⟩

theorem run_mem {z : V.Group} :
    z ∈ V.runs i ↔ i.val ≤ z.2.2.1.val := by
  rw [← List.mem_toFinset,runs,(V.ordering i).choose_spec.2.1,V.in_extras]

theorem level_ordered :
    (V.level a b i β).Pairwise V.scheme.before := by
  rw [level,List.pairwise_append]
  refine ⟨V.movements_ordered a i β,by simp,?_⟩
  intro P hP Q hQ
  obtain rfl := List.mem_singleton.mp hQ
  obtain ⟨z,hz,hP⟩ := List.mem_flatMap.mp hP
  intro x hx y hy
  obtain ⟨w,rfl⟩ := (V.member a β z).mp ⟨P,hP,hx⟩
  have hs := V.close_pos hy
  change V.position (V.event y) < V.position (V.event (V.spot (c:=c) a z w))
  refine V.second hs.1 (hs.2.trans_lt ?_)
  rw [item_tier]
  exact Nat.add_lt_add_of_le_of_lt ((V.run_mem i).mp hz) (by decide)

theorem level_stable : Stable β (V.level a b i β) :=
  (Stable.flatMap _ _ fun z _ => V.part_stable a β z).append (V.finish_stable a b i β)

#print axioms level_ordered
#print axioms level_stable
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
