import OrdersPaletteCost

/-!
# A single ordering of levels, candidates and auxiliary markers

Ranks increase with physical frequency. An entire run is kept together
in this order, regardless of the choice of marks or candidate.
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

abbrev Event (n c : ℕ) := Fin n × (Fin c ⊕ V.Item)
abbrev Group := (j : s.Leaf) × (τ : Gal(K/ℚ)) ×
  (l : Fin k) × Fin ((V.tape j τ).R l).len

def block : V.Item → Option V.Group
  | ⟨j,τ,.inr (some ⟨l,i,_⟩)⟩ => some ⟨j,τ,l,i⟩
  | _ => none

def targets (x : V.Event n c) (i : Fin (k+1)) : ℝ :=
  x.2.elim (fun _ => 0) (fun a => V.target a i)

def tier (x : V.Event n c) : ℕ := x.2.elim (fun _ => 0) V.rank

def serial {α : Type} [Fintype α] (x : α) : ℕ := (Fintype.equivFin α x).val
theorem serial_inj {α : Type} [Fintype α] :
    Function.Injective (serial (α:=α)) :=
  fun _ _ h => (Fintype.equivFin α).injective (Fin.ext h)

def owner (x : V.Event n c) := x.2.elim (fun _ => none) V.block

abbrev Key := ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ

def key (x : V.Event n c) : Key :=
  toLex (n - x.1.val,toLex (V.tier x,toLex (serial (V.owner x),serial x)))

theorem key_inj : Function.Injective (V.key (n:=n) (c:=c)) := by
  intro x y h
  exact serial_inj (congrArg (fun z : Key => (ofLex (ofLex (ofLex z).2).2).2) h)

def position (x : V.Event n c) := #{y : V.Event n c | V.key y < V.key x}

theorem pos_strict {x y : V.Event n c} (h : V.key x < V.key y) :
    V.position x < V.position y := by
  apply Finset.card_lt_card
  constructor
  · intro i hi
    rw [mem_filter] at hi ⊢
    exact ⟨hi.1,hi.2.trans h⟩
  intro h'
  have e := h' (mem_filter.mpr ⟨mem_univ x,h⟩)
  exact (lt_irrefl _ (mem_filter.mp e).2)

theorem first {x y : V.Event n c} (h : y.1 < x.1) :
    V.position x < V.position y := by
  apply V.pos_strict
  rw [Prod.Lex.lt_iff]
  exact Or.inl (show n - x.1.val < n - y.1.val by omega)

theorem second {x y : V.Event n c} (h : x.1 = y.1) (h' : V.tier x < V.tier y) :
    V.position x < V.position y := by
  apply V.pos_strict
  simp only [key,Prod.Lex.lt_iff,ofLex_toLex,h]
  exact Or.inr ⟨trivial,Or.inl h'⟩

theorem third {x y : V.Event n c} (h : x.1 = y.1) (h' : V.tier x = V.tier y)
    (h'' : serial (V.owner x) < serial (V.owner y)) :
    V.position x < V.position y := by
  apply V.pos_strict
  simp only [key,Prod.Lex.lt_iff,ofLex_toLex,h,h']
  exact Or.inr ⟨trivial,Or.inr ⟨trivial,Or.inl h''⟩⟩

theorem pos_inj : Function.Injective (V.position (n:=n) (c:=c)) := by
  intro x y h
  rcases lt_trichotomy (V.key x) (V.key y) with hl|he|hr
  · exact ((V.pos_strict hl).ne h).elim
  · exact V.key_inj he
  · exact ((V.pos_strict hr).ne h.symm).elim

#print axioms pos_inj
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
