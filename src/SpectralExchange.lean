import SpectralExchangeVolume

/-!
# The four adapted row changes for a symmetric exchange

A quotient increases the chosen orders and a graph decreases them.
At the other slots the auxiliary rows have uniformly low or uniformly
high orders, so that no change to their main flag is needed.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration.Exchange
open Finset Matrix Sum
open scoped Classical
variable {E : Type} [Field E] {ι : Type} [Fintype ι] {X : Type} {q f : ι → ℕ}

omit [Fintype ι] in
theorem off {i k : ι} (h : q k < f i) (ho : f ≤ q) :
    (1 : Matrix ι ι E) i k = 0 :=
  one_apply_ne fun e => (not_lt_of_ge (ho i)) (e ▸ h)

variable (E) in
def swapUp (h : q ≤ f) : Adapted E (Sum.elim q f) (Sum.elim f q) where
  e := Equiv.sumComm ι ι
  order := by rintro (i|i) <;> rfl
  M := fromBlocks 0 1 (-1) 1
  higher := by
    rintro (i|i) (k|k) he
    · rfl
    · exact off (q:=f) (f:=f) he le_rfl
    · exact neg_eq_zero.mpr (off (q:=q) (f:=q) he le_rfl)
    · exact off (q:=f) (f:=q) he h

variable (E) in
def swapDown (h : f ≤ q) : Adapted E (Sum.elim q f) (Sum.elim f q) where
  e := Equiv.sumComm ι ι
  order := by rintro (i|i) <;> rfl
  M := fromBlocks 1 1 (-1) 0
  higher := by
    rintro (i|i) (k|k) he
    · exact off (q:=q) (f:=f) he h
    · exact off (q:=f) (f:=f) he le_rfl
    · exact neg_eq_zero.mpr (off (q:=q) (f:=q) he le_rfl)
    · rfl

def stayUp (P : Matrix ι ι E) (h : ∀ i k, f i ≤ q k) :
    Adapted E (Sum.elim q f) (Sum.elim q f) where
  e := Equiv.refl _
  order _ := rfl
  M := fromBlocks 1 0 P 1
  higher := by
    rintro (i|i) (k|k) he
    · exact off (q:=q) (f:=q) he le_rfl
    · rfl
    · exact False.elim ((h i k).not_gt he)
    · exact off (q:=f) (f:=f) he le_rfl

def stayDown (P : Matrix ι ι E) (h : ∀ i k, q i ≤ f k) :
    Adapted E (Sum.elim q f) (Sum.elim q f) where
  e := Equiv.refl _
  order _ := rfl
  M := fromBlocks 1 P 0 1
  higher := by
    rintro (i|i) (k|k) he
    · exact off (q:=q) (f:=q) he le_rfl
    · exact False.elim ((h i k).not_gt he)
    · rfl
    · exact off (q:=f) (f:=f) he le_rfl

variable (E) in
theorem swapUp_unit (h : q ≤ f) : (swapUp E h).UnitVolume := by
  refine Adapted.two_blocks _ (d:=-1) (by simp) ?_ ?_ (.inr (by intros; rfl))
  · intro i k
    change -(1 : Matrix ι ι E) i k = _
    by_cases h : i = k <;> simp [one_apply,h]
  · exact fun i k => show (1 : Matrix ι ι E) i k = _ from Matrix.one_apply

variable (E) in
theorem swapDown_unit (h : f ≤ q) : (swapDown E h).UnitVolume := by
  refine Adapted.two_blocks _ (d:=-1) (by simp) ?_ ?_ (.inl (by intros; rfl))
  · intro i k
    change -(1 : Matrix ι ι E) i k = _
    by_cases h : i = k <;> simp [one_apply,h]
  · exact fun i k => show (1 : Matrix ι ι E) i k = _ from Matrix.one_apply

theorem stayUp_unit (P : Matrix ι ι E) (h : ∀ i k, f i ≤ q k) :
    (stayUp P h).UnitVolume :=
  Adapted.two_blocks _ (d:=1) (by simp) (fun i k => show (1 : Matrix ι ι E) i k = _ from Matrix.one_apply) (fun i k => show (1 : Matrix ι ι E) i k = _ from Matrix.one_apply)
    (.inl (by intros; rfl))

theorem stayDown_unit (P : Matrix ι ι E) (h : ∀ i k, q i ≤ f k) :
    (stayDown P h).UnitVolume :=
  Adapted.two_blocks _ (d:=1) (by simp) (fun i k => show (1 : Matrix ι ι E) i k = _ from Matrix.one_apply) (fun i k => show (1 : Matrix ι ι E) i k = _ from Matrix.one_apply)
    (.inr (by intros; rfl))

#print axioms swapUp_unit
#print axioms swapDown_unit
end ErdosWoods.Comparison.Orders.Filtration.Exchange
