import OrdersFrequency

/-!
# Marker indices for a multiple-level experiment

There is a single ambient finite type containing all possible candidate
and filler cells. Different histories activate different subsets.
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

open Schedule

abbrev Cell (c : ℕ) (j : s.Leaf) (τ : Gal(K/ℚ)) :=
  (Fin c × ι) ⊕ ι ⊕ (V.tape j τ).Piece

abbrev Address (c : ℕ) := (j : s.Leaf) × (τ : Gal(K/ℚ)) × V.Cell c j τ

abbrev Index (n c : ℕ) := Fin n × V.Address c

def event (x : V.Index n c) : V.Event n c :=
  (x.1,x.2.2.2.elim (fun p => .inl p.1) (fun q => .inr ⟨x.2.1,x.2.2.1,q⟩))

def scheme : Cells K s (V.Index n c) where
  leaf x := x.2.1
  label x := x.2.2.1
  pos x := V.position (V.event x)
  band x := x.2.2.2.elim (fun p => M.band p.2) (fun q => V.band ⟨x.2.1,x.2.2.1,q⟩)

def spaces (b : Fin c) (i : Fin (k+1)) (j : s.Leaf) (τ : Gal(K/ℚ)) : Finset (V.Cell c j τ) :=
  ((A j τ i).map (Function.Embedding.sectR b _)).disjSum
    (univ.disjSum ((V.tape j τ).active i))

def close (a : Fin n) (b : Fin c) (i : Fin (k+1)) : Finset (V.Index n c) :=
  (univ.sigma fun j => univ.sigma fun τ => V.spaces b i j τ).map
    (Function.Embedding.sectR a _)

def core (a : Fin n) (b : Fin c) (j : s.Leaf) (τ : Gal(K/ℚ)) (x : ι) : V.Index n c :=
  (a,⟨j,τ,.inl (b,x)⟩)

def aux (a : Fin n) (x : V.Item) : V.Index n c := (a,⟨x.1,x.2.1,.inr x.2.2⟩)

theorem close_mem (a u : Fin n) (b : Fin c) (i : Fin (k+1)) (j τ w) :
    (u,⟨j,τ,w⟩) ∈ V.close a b i ↔ u = a ∧ w ∈ V.spaces b i j τ := by
  rw [close,mem_map]
  constructor
  · rintro ⟨⟨j',τ',w'⟩,h,e⟩
    change ((a,⟨j',τ',w'⟩) : V.Index n c) = (u,⟨j,τ,w⟩) at e
    cases e
    exact ⟨rfl,(mem_sigma.mp (mem_sigma.mp h).2).2⟩
  · rintro ⟨rfl,h⟩
    exact ⟨_,mem_sigma.mpr ⟨mem_univ _,mem_sigma.mpr ⟨mem_univ _,h⟩⟩,rfl⟩

theorem core_mem (a : Fin n) (b r : Fin c) (i : Fin (k+1)) (j τ x) :
    V.core a r j τ x ∈ V.close a b i ↔ r = b ∧ x ∈ A j τ i := by
  rw [core,close_mem,spaces,inl_mem_disjSum,mem_map]
  constructor
  · rintro ⟨_,y,hy,e⟩
    change (b,y) = (r,x) at e
    cases e
    exact ⟨rfl,hy⟩
  · rintro ⟨rfl,h⟩
    exact ⟨rfl,x,h,rfl⟩

theorem aux_mem (a : Fin n) (b : Fin c) (i : Fin (k+1)) (x : V.Item) :
    V.aux a x ∈ V.close a b i ↔ x ∈ V.needed i := by
  rcases x with ⟨j,τ,x|x⟩ <;>
    rw [aux,close_mem,spaces,inr_mem_disjSum,and_iff_right rfl]
  · simp [V.head_mem i j τ x]
  · rw [inr_mem_disjSum,V.tail_mem]

theorem close_pos {a : Fin n} {b : Fin c} {i : Fin (k+1)} {x : V.Index n c}
    (h : x ∈ V.close a b i) : x.1 = a ∧ V.tier (V.event x) ≤ i.val + 1 := by
  rcases x with ⟨u,⟨j,τ,x|x⟩⟩
  · exact ⟨((V.close_mem ..).mp h).1,Nat.zero_le _⟩
  · have hu := ((V.close_mem ..).mp h).1
    subst u
    have hh := (V.aux_mem a b i ⟨j,τ,x⟩).mp h
    exact ⟨rfl,(mem_filter.mp hh).2⟩

#print axioms close_pos
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
