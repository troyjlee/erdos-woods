import SelectedEstimate
import SelectedReadCommon

/-!
# Common intervals for the two marked columns

Partition the whole interval [1,H) along the slot endpoints and any
additional trace-profile cuts. Both columns use the same partition.
The choice of rational sample within each piece leaves the primary
orders and labels unchanged. Intervals beyond the last mark are kept.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Discount
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open Haar Selected
open scoped Classical

structure Layout (s : Size) where
  domain : Band
  start : domain.lo = 1
  high : (limit s:ℝ) ≤ domain.hi
  extra : Finset ℝ
  cells : Division domain (endpoints s ∪ extra)

namespace Layout
variable {s : Size} (A : Layout s)

def make (s : Size) (H : ℝ) (hi : (limit s:ℝ) ≤ H) (extra : Finset ℝ) : Layout s where
  domain := ⟨1,H,zero_lt_one,lt_of_lt_of_le (by
    exact_mod_cast (by unfold limit; omega : 1 < limit s)) hi⟩
  start := rfl
  high := hi
  extra := extra
  cells := division _ _

abbrev Piece := ↥A.cells.parts
abbrev Label := Bool × A.Piece

def main (a : A.Label) := Haar.order s a.1 (sample a.2)
def mark (a : A.Label) := lookup s a.1 (sample a.2)
def offset (t : A.Piece → ℕ) (n : ℕ) (a : A.Label) := n*t a.2 - n/2*A.main a

def Enough (t : A.Piece → ℕ) := ∀ a, A.main a ≤ 2*t a.2

theorem order_le (b : Bool) (z : ℝ) : Haar.order s b z ≤ 2 := by
  rw [order_lookup]
  cases lookup s b z <;> simp [layersAt]
  split <;> decide

theorem main_le (a : A.Label) : A.main a ≤ 2 := order_le _ _

theorem enough_of_pos {t : A.Piece → ℕ} (h : ∀ I, 1 ≤ t I) : A.Enough t := by
  intro a
  have := A.main_le a
  have := h a.2
  omega

theorem offset_add {t : A.Piece → ℕ} (h : A.Enough t) (n : ℕ) (a : A.Label) :
    A.offset t n a + n/2*A.main a = n*t a.2 := by
  apply Nat.sub_add_cancel
  calc
    _ ≤ n/2*(2*t a.2) := Nat.mul_le_mul_left _ (h a)
    _ = (n/2*2)*t a.2 := (Nat.mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

theorem apart (a b : A.Label) (h : a.1 = b.1) (u : ℝ) (ha : u ∈ a.2.val)
    (hb : u ∈ b.2.val) : a = b := by
  apply Prod.ext h
  apply Subtype.ext
  by_contra e
  exact Set.disjoint_left.mp (A.cells.apart _ a.2.property _ b.2.property e) ha hb

theorem lookup_const (b : Bool) {I : Band} (hI : I ∈ A.cells.parts) {u v : ℝ}
    (hu : u ∈ I) (hv : v ∈ I) : lookup s b u = lookup s b v := by
  have hh (x : Slot) (hx : x ∈ s.slots) :
      u ∈ Set.Ico (x.a:ℝ) x.b ↔ v ∈ Set.Ico (x.a:ℝ) x.b := by
    apply (A.cells.clean I hI).segment hu hv <;>
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨x,List.mem_toFinset.mpr hx,by simp⟩)))
  cases he : lookup s b u with
  | none =>
    symm
    apply lookup_none.mpr
    intro x hx
    exact lookup_none.mp he x ⟨hx.1,hx.2.1,(hh x hx.1).mpr hx.2.2⟩
  | some x =>
    obtain ⟨h₁,h₂,h₃⟩ := lookup_some.mp he
    exact (lookup_some.mpr ⟨h₁,h₂,(hh x h₁).mp h₃⟩).symm

theorem order_const (b : Bool) {I : Band} (hI : I ∈ A.cells.parts) {u v : ℝ}
    (hu : u ∈ I) (hv : v ∈ I) : Haar.order s b u = Haar.order s b v := by
  have hh : u ∈ Set.Ico (6-(s.width:ℝ)) (6+s.width) ↔
      v ∈ Set.Ico (6-(s.width:ℝ)) (6+s.width) := by
    apply (A.cells.clean I hI).segment hu hv <;>
      exact mem_union_left _ (mem_union_left _ (mem_union_left _ (by simp)))
  rw [order_lookup,order_lookup,A.lookup_const b hI hu hv]
  simp only [layersAt,hh]

theorem main_at (a : A.Label) {u : ℝ} (hu : u ∈ a.2.val) :
    A.main a = Haar.order s a.1 u :=
  A.order_const a.1 a.2.property (sample_mem _) hu

theorem mark_at (a : A.Label) {u : ℝ} (hu : u ∈ a.2.val) :
    A.mark a = lookup s a.1 u :=
  A.lookup_const a.1 a.2.property (sample_mem _) hu

#print axioms main_at
end Layout
end ErdosWoods.Comparison.Orders.Discount
