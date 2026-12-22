import SelectedArchiveUnique

/-! # The candidate-independent part of each selected marker history -/

set_option autoImplicit false
set_option maxHeartbeats 800000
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
variable (D : Instructions M A P symbol penalty H B n c)
    (h : ℕ) (p : Fin n) (b : Fin c) (F : Face M A P symbol penalty H B)
variable {w z : ℝ} {ℓ : ℕ}

open Schedule OAI.NumberTheory.Transcendence.Arith
variable {q : ℕ} {δ : ℝ} (V : Palette q M A δ)
    {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

open OAI.NumberTheory.Beal.Cone WindowPrice ProbeCalculus Discount Filter
open Sweep.Bands
variable {η : ℝ} {I : Sector} {dir : Direction η s I}
    {m : Type} [Fintype m] [Nonempty m]
    (A₀ : Method β m s) (x : (Fin n → α) → Source K m dir)

variable {R : Type} [Fintype R] (r : R → α)
  {ε : ℝ} (hh : 0 ≤ ε) {U g : ℝ} (Z : V.Display n c U g)

/-- Earlier levels with their actual letters and all fillers of the current level. -/
def pastCells (l : slices p α) : Finset (V.Index n c) :=
  univ.filter fun x =>
    (∃ ha : x.1 < p, V.Present x.1 (D.pick x.1) (symbol (l ⟨x.1,ha.ne⟩)) β x) ∨
      ∃ u : V.Item, x = V.aux p u

def current (i : Fin (k+1)) : Finset (V.Index n c) :=
  univ.filter fun x => ∃ j τ u, x = V.core p b j τ u ∧ u ∈ A j τ i

lemma earlier_gap (l : slices p α) {x : V.Index n c} (hx : x ∈ D.pastCells p V β l) :
    V.position (p,.inl b) < V.position (V.event x) := by
  rcases (mem_filter.mp hx).2 with ⟨h,_⟩|⟨a,rfl⟩
  · exact V.first h
  · refine V.second ?_ ?_
    · rfl
    change 0 < V.rank a
    rcases a with ⟨j,τ,u|(_|u)⟩ <;> simp [rank]

lemma disjoint_cells (l : slices p α) (i : Fin (k+1)) :
    Disjoint (D.pastCells p V β l) (current p b V i) := by
  refine disjoint_left.mpr fun x he hc => ?_
  obtain ⟨j,τ,u,rfl,_⟩ := (mem_filter.mp hc).2
  exact lt_irrefl _ (D.earlier_gap p b V β l he)

omit [Fintype R] in
lemma earlier_history (u : slices p α × R) (w : V.Index n c) :
    (V.history β (D.itinerary p b r u)).Has () w ↔
      w ∈ D.pastCells p V β u.1 ∪ current p b V (symbol (r u.2)) := by
  rw [V.history_iff, mem_union, pastCells, current]
  simp only [mem_filter,mem_univ,true_and]
  simp only [itinerary,Appended,insertAt,fiber,Tensor.peel_here,List.mem_append,
    List.mem_singleton]
  constructor
  · rintro ⟨a,ha|rfl,P,hP,hw⟩
    · left; left
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
      have h₀ : j < p := mem_levels.mp hj
      have h₁ : w.1 = j := V.within _ _ _ β hP hw
      have h₂ : Tensor.peel p (fun _ => α) (r u.2,u.1) j = u.1 ⟨j,h₀.ne⟩ :=
        Tensor.peel_else (R:=fun _ => α) p (r u.2,u.1) ⟨j,h₀.ne⟩
      simp only [h₂] at hP
      subst j
      exact ⟨h₀,_,hP,hw⟩
    · have h₁ : w.1 = p := V.within _ _ _ β hP hw
      rcases w with ⟨a,j,τ,⟨e,i⟩|w⟩ <;> change a = p at h₁ <;> subst a
      · obtain ⟨rfl,hi⟩ := (V.present_core p b (symbol (r u.2)) β e j τ i).mp ⟨P,hP,hw⟩
        exact Or.inr ⟨j,τ,i,rfl,hi⟩
      · exact Or.inl (Or.inr ⟨⟨j,τ,w⟩,rfl⟩)
  · rintro ((⟨h,hp⟩|⟨a,rfl⟩)|⟨j,τ,i,rfl,hi⟩)
    · refine ⟨_,Or.inl (scheduled (symbol:=symbol) (pick:=D.pick) (row:=_)
        (mem_active.mpr h)),?_⟩
      rw [show Tensor.peel p (fun _ => α) (r u.2,u.1) w.1 =
        u.1 ⟨w.1,h.ne⟩ from Tensor.peel_else (R:=fun _ => α) p (r u.2,u.1) ⟨w.1,h.ne⟩]
      exact hp
    · exact ⟨_,Or.inr rfl,V.present_aux p b _ β a⟩
    · exact ⟨_,Or.inr rfl,(V.present_core p b _ β b j τ i).mpr ⟨rfl,hi⟩⟩

#print axioms earlier_history
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
