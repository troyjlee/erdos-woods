import OrdersLevelOrder

/-!
# Every auxiliary cell and exactly the prescribed actual cells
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

theorem level_paid [IsGalois ℚ K]
    {P : Operation K D s (V.Index n c)} (h : P ∈ V.level a b i β) :
    V.scheme.Paid P := by
  rcases List.mem_append.mp h with h|h
  · obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp h
    exact V.part_paid a β z hz
  · rw [List.mem_singleton.mp h]
    exact V.finish_paid a b i β

theorem level_covers [IsGalois ℚ K] {V : Palette D M A δ} (Z : V.Display n c H g)
    (he : 0 ≤ ε) (hd : 0 ≤ δ) (hw : 2*((k:ℝ)+1)*δ ≤ ε)
    {P : Operation K D s (V.Index n c)} (h : P ∈ V.level a b i β) :
    V.scheme.Covers Z.timeAt he P := by
  rcases List.mem_append.mp h with h|h
  · obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp h
    exact part_covers a β Z he z hz
  · rw [List.mem_singleton.mp h]
    exact Z.finish_covers a b i β he hd hw

theorem within {P : Operation K D s (V.Index n c)} (hp : P ∈ V.level a b i β)
    {x : V.Index n c} (hx : x ∈ P.cells) : x.1 = a := by
  rcases List.mem_append.mp hp with h|h
  · obtain ⟨z,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨w,rfl⟩ := (V.member a β z).mp ⟨P,h,hx⟩
    rfl
  · obtain rfl := List.mem_singleton.mp h
    exact (V.close_pos hx).1

theorem different {a' : Fin n} {b' : Fin c} {i' : Fin (k+1)}
    {P Q : Operation K D s (V.Index n c)}
    (h : a < a') (hp : P ∈ V.level a b i β) (hq : Q ∈ V.level a' b' i' β) :
    V.scheme.before P Q := by
  intro x hx y hy
  change V.position (V.event y) < V.position (V.event x)
  apply V.first
  change x.1 < y.1
  rwa [V.within a b i β hp hx,V.within a' b' i' β hq hy]

def Present (x : V.Index n c) := ∃ P ∈ V.level a b i β, x ∈ P.cells

theorem present_core (d : Fin c) (j τ u) :
    V.Present a b i β (V.core a d j τ u) ↔ d = b ∧ u ∈ A j τ i := by
  rw [← V.core_mem]
  refine ⟨?_,fun h => ⟨V.finish a b i β,List.mem_append_right _ (List.mem_singleton_self _),h⟩⟩
  rintro ⟨P,hP,hx⟩
  rcases List.mem_append.mp hP with h|h
  · obtain ⟨z,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨w,e⟩ := (V.member a β z).mp ⟨P,h,hx⟩
    have ht := congrArg (fun x => V.tier (V.event x)) e
    rw [V.item_tier] at ht
    exact (Nat.zero_ne_add_one _ ht).elim
  obtain rfl := List.mem_singleton.mp h
  exact hx

theorem present_aux (x : V.Item) :
    V.Present a b i β (V.aux a x) := by
  by_cases h : x ∈ V.needed i
  · exact ⟨V.finish a b i β,List.mem_append_right _ (List.mem_singleton_self _),
      (V.aux_mem a b i x).2 h⟩
  rcases x with ⟨j,τ,x|x⟩
  · exact (h (V.head_mem i j τ x)).elim
  rw [tail_mem] at h
  rcases x with _|⟨l,u,w⟩
  · exact (h (Ladder.none_mem ..)).elim
  rw [Ladder.some_mem] at h
  let z : V.Group := ⟨j,τ,l,u⟩
  have hz : z ∈ V.runs i := (V.run_mem i).2
    (show i.val ≤ l.val by change ¬ l.val+1 ≤ i.val at h; omega)
  obtain ⟨P,hP,hc⟩ := (V.member a β z (c:=c) (x:=V.spot a z w)).2 ⟨w,rfl⟩
  exact ⟨P,List.mem_append_left _ (List.mem_flatMap.mpr ⟨z,hz,hP⟩),hc⟩

#print axioms level_paid
#print axioms present_core
#print axioms present_aux
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
