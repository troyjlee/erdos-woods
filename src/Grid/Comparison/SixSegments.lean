module

public import Grid.Comparison.SixBands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reciprocal intervals for the two quadratic fees

Store frequency endpoints in twentieths. This common denominator
handles every width in the catalog and makes the overlap tests small
integer comparisons. The reciprocal endpoints are then 20/B and 20/A.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral

structure Segment where
  A : ℕ
  B : ℕ
  index : ℕ
  order : ℕ
  deriving DecidableEq, Repr

def Size.ticks : Size → ℕ
  | .n8 => 55
  | .n16 => 40
  | .n32 => 25
  | .n50 => 18

theorem Size.ticks_eq (s : Size) : (s.ticks:ℚ)/20 = s.width := by
  cases s <;> decide +kernel

def Size.partition (s : Size) (x : Slot) : List Segment :=
  if x.k = 1 ∧ x.i = 0 then
    [⟨20,120-s.ticks,0,1⟩, ⟨120-s.ticks,120+s.ticks,0,2⟩, ⟨120+s.ticks,220,0,1⟩]
  else [⟨20*x.a,20*x.b,x.i,1⟩]

def column (s : Size) (k : ℕ) : List Segment :=
  (s.slots.filter (fun x => x.k == k)).flatMap s.partition

def limit (s : Size) : ℕ := 12*s.number + 11

namespace Segment

def l (I : Segment) : ℚ := 20 / I.B
def r (I : Segment) : ℚ := 20 / I.A
def length (I : Segment) : ℚ := I.r - I.l

def Good (s : Size) (I : Segment) : Prop :=
  20 ≤ I.A ∧ I.A < I.B ∧ I.B ≤ 20*limit s ∧ (I.order = 1 ∨ I.order = 2)

instance (s : Size) (I : Segment) : Decidable (I.Good s) := by unfold Good; infer_instance

theorem Good.bounds {s : Size} {I : Segment} (h : I.Good s) : 0 < I.l ∧ I.l < I.r := by
  obtain ⟨a,b,_⟩ := h
  have h0 := show 0 < (I.A:ℚ) by exact_mod_cast (by omega : 0 < I.A)
  have h1 := show (I.A:ℚ) < I.B by exact_mod_cast b
  have h2 := h0.trans h1
  unfold l r
  exact ⟨by positivity,div_lt_div_of_pos_left (by norm_num) h0 h1⟩

theorem Good.pos {s : Size} {I : Segment} (h : I.Good s) : 0 < I.length :=
  sub_pos.mpr h.bounds.2

end Segment

def Ordered (xs : List Segment) := xs.Pairwise (fun I J => I.B ≤ J.A)

instance (xs : List Segment) : Decidable (Ordered xs) := by unfold Ordered; infer_instance

def ColumnCheck (s : Size) (k : ℕ) : Prop :=
  Ordered (column s k) ∧ ∀ I ∈ column s k, I.Good s

instance (s : Size) (k : ℕ) : Decidable (ColumnCheck s k) := by
  unfold ColumnCheck
  infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem column_check (s : Size) {k : ℕ} (hk : k = 1 ∨ k = 5) : ColumnCheck s k := by
  rcases hk with rfl|rfl <;> cases s <;> decide +kernel

theorem column_mem {s : Size} {k : ℕ} {I : Segment} :
    I ∈ column s k ↔ ∃ x ∈ s.slots, x.k = k ∧ I ∈ s.partition x := by
  simp [column,List.mem_flatMap,and_assoc]

end ErdosWoods.Comparison.Four.Spectral
