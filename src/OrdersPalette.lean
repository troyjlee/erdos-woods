import OrdersSpacing

/-!
# Common marker data for all symbols, leaves and automorphisms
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

abbrev Pattern (K : Type) [Field K] [NumberField K] (s : Shape) (k : ℕ) (ι : Type) :=
  s.Leaf → Gal(K/ℚ) → Fin (k+1) → Finset ι


/-- Every filler carries a prescribed placement on each of the
completion circles, even when it is not active at that symbol. -/
structure Palette (D : ℕ) (M : Mesh ι) (A : Pattern K s k ι) (δ : ℝ) where
  clock : Clock K D k δ
  tape (j τ) : Ladder K D M (A j τ) clock.level δ
  tagged (j τ i x) : ((tape j τ).R i).label x = τ
  wide (j τ) : 1 ≤ residual M (A j τ) clock.level 0 - M.high
  head (j : s.Leaf) (τ : Gal(K/ℚ)) : Fin (k+1) → ι → ℝ
  tail (j τ) : Fin (k+1) → (tape j τ).Piece → ℝ
  obey (j τ i) : M.Beds (A j τ i) (tape j τ).base ((tape j τ).active i)
    (head j τ i) (tail j τ i)

namespace Palette

variable {A : Pattern K s k ι}

theorem build {C : Clock K (D*q) k (exp (-t))} (h : C.Resolves M D t)
    (A : Pattern K s k ι) (hD : 0 < D) (hq : q.Prime) (ht : 0 ≤ t) :
    ∃ P : Palette (D*q) M A (exp (-t)), P.clock = C := by
  choose F ht hw using fun j τ => Clock.nested h (A j τ) τ hD hq ht
  choose f g hg using fun j τ => (F j τ).plans
  exact ⟨⟨C,F,ht,hw,f,g,hg⟩,rfl⟩

variable (V : Palette D M A δ)

/-- First coordinate is the leaf and second is the marker label.
The left summand of the final coordinate consists of the common
reserve cells. The right one contains all other filler groups. -/
abbrev Item := (j : s.Leaf) × (τ : Gal(K/ℚ)) × (ι ⊕ (V.tape j τ).Piece)

def band (x : V.Item) : Band :=
  Sum.elim M.band (V.tape x.1 x.2.1).base x.2.2

def target (x : V.Item) (i : Fin (k+1)) : ℝ :=
  Sum.elim (V.head x.1 x.2.1 i) (V.tail x.1 x.2.1 i) x.2.2

def rank (x : V.Item) : ℕ :=
  match x.2.2 with
  | .inl _ => 1
  | .inr none => 1
  | .inr (some p) => p.1.val+2

def needed (i : Fin (k+1)) := univ.filter (fun x : V.Item => V.rank x ≤ i.val+1)

theorem head_mem (i : Fin (k+1)) (j τ x) :
    (⟨j,τ,.inl x⟩ : V.Item) ∈ V.needed i := by
  rw [needed,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  exact Nat.succ_pos _

theorem tail_mem (i : Fin (k+1)) (j τ x) :
    (⟨j,τ,.inr x⟩ : V.Item) ∈ V.needed i ↔ x ∈ (V.tape j τ).active i := by
  rcases x with _|⟨l,u⟩
  · rw [needed,Finset.mem_filter,and_iff_right (Finset.mem_univ _),iff_true_intro (Ladder.none_mem ..),iff_true]
    exact Nat.succ_pos _
  rw [needed,Finset.mem_filter, and_iff_right (Finset.mem_univ _), Ladder.some_mem]
  change l.val+2 ≤ i.val+1 ↔ l.val+1 ≤ i.val
  omega

def width (j : s.Leaf) := ∑ τ, (M.high + (V.tape j τ).size)

theorem card (j : s.Leaf) (τ : Gal(K/ℚ)) :
    (Fintype.card (ι ⊕ (V.tape j τ).Piece):ℝ) ≤
      Fintype.card ι + V.clock.level (Fin.last k)/log 2 := by
  rw [Fintype.card_sum,Nat.cast_add]
  apply add_le_add_right
  rw [le_div_iff₀ (log_pos (by norm_num))]
  exact ((V.tape j τ).count (V.wide j τ)).trans
    ((le_add_of_nonneg_left M.pos.le).trans (V.tape j τ).total)

#print axioms build
#print axioms card
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
