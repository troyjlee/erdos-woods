import OrdersRawBound

/-!
# Independent input coordinates of a raw field tree
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open Filter OAI.NumberTheory.Beal Cone ProbeCalculus
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {A : Env X} {B : Env Y} {I : Sector} {a : Angle} {t : ℝ}
variable {F : Type} [Field F] [Finite F] {n : ℕ}

variable {W : World L} {s : Shape} {η H c B₀ z : ℝ} {k m : ℕ}
variable {q : Direction η s I} {ht : s.height ≤ m}

namespace Shape

def keys : (s : Shape) → ℕ → ℕ → s.Leaf → ℕ
  | .leaf,k,m,_ => Batch.size k m
  | .fork l _,k,m,.inl i => l.keys k m.pred i
  | .fork _ r,k,m,.inr i => r.keys k m.pred i

theorem keys_eq (s : Shape) (k m : ℕ) (j : s.Leaf) :
    s.keys k m j = Batch.size k (m-s.depth j) := by
  induction s generalizing m with
  | leaf => simp [keys,depth]
  | fork l r hl hr =>
    rcases (show l.Leaf ⊕ r.Leaf from j) with i|i
    · simp only [keys,hl,depth,Sum.elim_inl]
      congr 1
      rw [Nat.pred_eq_sub_one]; omega
    · simp only [keys,hr,depth,Sum.elim_inr]
      congr 1
      rw [Nat.pred_eq_sub_one]; omega

theorem keys_le (s : Shape) (k m : ℕ) (j : s.Leaf) :
    s.keys k m j ≤ Batch.size k m := by
  rw [keys_eq,Batch.size_eq,Batch.size_eq]
  gcongr
  norm_num

theorem keys_sum (s : Shape) (ht : s.height ≤ m) :
    (∑ j, s.keys k m j) = Batch.size k m := by
  induction s generalizing m with
  | leaf =>
    change (∑ _ : Unit, Batch.size k (m-0)) = _
    simp
  | fork l r hl hr =>
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero _ ht)
    | succ m =>
      rw [sum_fork]
      change (∑ j, l.keys k m j) + (∑ j, r.keys k m j) = _
      rw [hl (Batch.childL ht),hr (Batch.childR ht),Batch.size,two_mul]

end Shape

namespace Batch

def track (L : Series u) (F : Type) [Field F] [Finite F] (H : ℝ) (k : ℕ) :
    (m : ℕ) → {s : Shape} → {I : Sector} → (q : Direction η s I) → (ht : s.height ≤ m) →
    Walk H (raw L F H k m q ht)
  | 0,_,I,.leaf _ _,_ => .leaf I _
  | _+1,_,I,.leaf _ _,_ => .leaf I _
  | 0,_,_,.fork _ _ _ _,h => False.elim ((Nat.not_succ_le_zero _) h)
  | m+1,_,_,.fork _ _ x y,h =>
    .fork (track L F H k m x (childL h)) (track L F H k m y (childR h))

theorem track_within :
    (track L F H k m q ht).Within η m := by
  induction q generalizing m with
  | leaf => cases m <;> exact True.intro
  | fork a h x y hx hy =>
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero _ ht)
    | succ m =>
      exact ⟨h,hx,hy⟩

def source (L : Series u) (F : Type) [Field F] [Finite F] (H : ℝ) (k : ℕ) :
    (m : ℕ) → {s : Shape} → {I : Sector} → (q : Direction η s I) → (ht : s.height ≤ m) →
    (j : s.Leaf) → (raw L F H k m q ht).X → Fin (s.keys k m j) → F
  | 0,_,_,.leaf _ _,_,_,w => w
  | _+1,_,_,.leaf _ _,_,_,w => w
  | 0,_,_,.fork _ _ _ _,h,_,_ => False.elim ((Nat.not_succ_le_zero _) h)
  | m+1,_,_,.fork _ _ x _,h,.inl j,w =>
    source L F H k m x (childL h) j w.1.1
  | m+1,_,_,.fork _ _ _ y,h,.inr j,w =>
    source L F H k m y (childR h) j w.1.2

theorem source_typed (j : s.Leaf) :
    (raw L F H k m q ht).env.Typed (q.sector j) (source L F H k m q ht j) := by
  induction q generalizing m with
  | leaf I hm => cases m <;> exact fun _ _ e => e le_rfl
  | @fork l r a h x y hx hy =>
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero _ ht)
    | succ m =>
      rcases (show l.Leaf ⊕ r.Leaf from j) with j|j
      · exact fun _ _ e => hx (m:=m) (ht:=childL ht) j e.1.1
      · exact fun _ _ e => hy (m:=m) (ht:=childR ht) j e.1.2

#print axioms source_typed
end Batch
end ErdosWoods.Comparison.Orders.Tree
