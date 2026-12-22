import OrdersVisitOrder

/-!
# Capacity and sector coverage of the nonterminal filler groups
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

variable (z : V.Group) {P : Operation K D s (V.Index n c)}

theorem part_mem (h : P ∈ V.part c a β z) :
    ∃ w B, P = (V.run z).digits.insertStep β (V.run z).safe z.1
      (V.spot (c:=c) a z) B w := by
  obtain ⟨w,_,hw⟩ := Sites.visits_mem β (V.run z).digits (V.run z).safe z.1
    (V.spot (c:=c) a z) h
  exact ⟨w,hw⟩

theorem member {x : V.Index n c} :
    (∃ P ∈ V.part c a β z, x ∈ P.cells) ↔ ∃ w, x = V.spot a z w := by
  constructor
  · rintro ⟨P,hP,hx⟩
    obtain ⟨w,B,rfl⟩ := V.part_mem a β z hP
    exact ⟨w,mem_singleton.mp hx⟩
  rintro ⟨w,rfl⟩
  have h : w ∈ V.order c a z := List.mem_toFinset.mp
    (by rw [order,(V.visiting (c:=c) a z).choose_spec.2.1]; exact mem_univ _)
  have hm : {V.spot (c:=c) a z w} ∈ (V.part c a β z).map Operation.cells := by
    rw [part,Sites.visits_map]
    exact List.mem_map.mpr ⟨w,h,rfl⟩
  obtain ⟨P,hP,he⟩ := List.mem_map.mp hm
  exact ⟨P,hP,he.symm ▸ mem_singleton_self _⟩

theorem part_factor (j : s.Leaf) :
    factor (V.part c a β z) j = if j = z.1 then (V.run z).p else 1 := by
  obtain ⟨w⟩ := (V.run z).active
  have h : w ∈ V.order c a z := List.mem_toFinset.mp
    (by rw [order,(V.visiting (c:=c) a z).choose_spec.2.1]; exact mem_univ _)
  rw [part,Sites.visits_factor]
  have hs : V.order c a z ≠ [] := List.ne_nil_of_mem h
  by_cases e : j = z.1
  · rw [ite_eq_left ⟨e,rfl,hs⟩,ite_eq_left e]
  · rw [ite_eq_right (fun h => e h.1),ite_eq_right e]

theorem part_length (j : s.Leaf) :
    length (V.part c a β z) j = if j = z.1 then finrank ℚ K * log (V.run z).p else 0 := by
  obtain ⟨hn,hu,_⟩ := (V.visiting (c:=c) a z).choose_spec
  rw [part,Sites.visits_length,order,←List.sum_toFinset _ hn,hu,(V.run z).paid]

theorem spot_length (w : (V.run z).ι) :
    (V.scheme.band (V.spot (c:=c) a z w)).len = (V.run z).digits.length w := by
  exact segment_len ((log_pos (by norm_num : (1:ℝ)<2)).trans_le ((V.run z).digits.lower w))

theorem spot_label (w : (V.run z).ι) :
    V.scheme.label (V.spot (c:=c) a z w) = (V.run z).digits.label w :=
  (V.tagged z.1 z.2.1 z.2.2.1 ⟨z.2.2.2,w⟩).symm

theorem part_paid (h : P ∈ V.part c a β z) :
    V.scheme.Paid P := by
  obtain ⟨w,B,rfl⟩ := V.part_mem a β z h
  apply Cells.paid_insert
  exact (V.spot_length a z w).le

theorem part_covers {V : Palette D M A δ} (Z : V.Display n c H g) (he : 0 ≤ ε)
    (z : V.Group) {P : Operation K D s (V.Index n c)} (h : P ∈ V.part c a β z) :
    V.scheme.Covers Z.timeAt he P := by
  obtain ⟨w,B,rfl⟩ := V.part_mem a β z h
  apply Cells.covers_insert
  · rfl
  · exact V.spot_label a z w
  · exact (V.spot_length a z w).ge

#print axioms member
#print axioms part_covers
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
