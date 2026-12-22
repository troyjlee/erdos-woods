import SpectralAdapted

/-!
# Composing splittings of a common flag

Every map of packet coordinates is independent of the slot. At each
slot the new orders have their own adapted row change. The relation
on the output indices specifies which earlier entries may occur in
these rows in addition to the prescribed leading coordinates.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Matrix
open scoped Classical
variable {E : Type} [Field E] {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
  {X : Type}

structure Scene (E X ι : Type) where
  order : X → ι → ℕ
  rows : X → Matrix ι ι E

def packets (E : Type) [Field E] (q : X → ι → ℕ) : Scene E X ι := ⟨q,fun _ => 1⟩

structure Move (A : Scene E X ι) (B : Scene E X κ) (R : κ → κ → Prop) where
  L : Matrix ι κ E
  T : ∀ x, Adapted E (A.order x) (B.order x)
  regular : ∀ x, (T x).Regular
  leading : ∀ x i j, ¬ R i j → ((T x).M * A.rows x * L) i j = B.rows x i j

namespace Move
variable {A : Scene E X ι} {B : Scene E X κ} {D : Scene E X ν}
  {R : κ → κ → Prop} {S : ν → ν → Prop} (F : Move A B R) (G : Move B D S)

def Respects (R : κ → κ → Prop) (G : Move B D S) : Prop :=
  ∀ x i j k l, (G.T x).M i j ≠ 0 → R j k → G.L k l ≠ 0 → S i l

omit [Fintype ν] in
theorem chain (h : Respects R G) (x : X) (i l : ν) (hil : ¬ S i l) :
    (((G.T x).M * (F.T x).M) * A.rows x * (F.L * G.L)) i l = D.rows x i l := by
  rw [← G.leading x i l hil, Matrix.mul_assoc (G.T x).M, ← Matrix.mul_assoc _ F.L, Matrix.mul_assoc (G.T x).M]
  simp only [mul_apply]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : G.L k l = 0
  · rw [hk,mul_zero,mul_zero]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : (G.T x).M i j = 0
  · rw [hj,zero_mul,zero_mul]
  have hf := F.leading x j k fun e => hil (h x i j k l hj e hk)
  simp only [mul_apply] at hf
  rw [hf]

def trans (h : Respects R G) : Move A D S where
  L := F.L * G.L
  T x := (F.T x).trans (G.T x)
  regular x := (F.regular x).trans (G.regular x)
  leading := F.chain G h

omit [Fintype ν] in
theorem volume_trans (h : Respects R G) (x : X) (j : ℕ) :
    ((F.trans G h).T x).volume j = (G.T x).volume j * (F.T x).volume j :=
  Adapted.volume_trans _ _ _

def identity (A : Scene E X ι) (R : ι → ι → Prop) : Move A A R where
  L := 1
  T x := .identity E (A.order x)
  regular _ _ := by simp
  leading x i j _ := by simp [Adapted.identity]

def weaken {R' : κ → κ → Prop} (h : ∀ i j, R i j → R' i j) : Move A B R' where
  L := F.L
  T := F.T
  regular := F.regular
  leading x i j he := F.leading x i j fun e => he (h i j e)

end Move

open ErdosWoods.Comparison.Orders.Symmetric
variable {β : Type} [LinearOrder β] [Fintype β] {N : β → ℕ}

/-- The last block coordinates have prescribed symmetric powers. -/
def blocks (o : X → Column N → ℕ) (P : X → β → Pairing E) : Scene E X (Column N) where
  order := o
  rows x := of fun i j =>
    if h : i.1 = j.1 then rho (N j.1) (P x j.1) (h ▸ i.2) j.2 else 0

def earlier (i j : Column N) := j.1 < i.1

def Move.lift {q : X → ι → ℕ} {o : X → Column N → ℕ} {P : X → β → Pairing E}
    (F : Move (packets E q) (blocks o P) earlier) (x : X) :
    Lift F.L (q x) (o x) (P x) 1 where
  nonzero := one_ne_zero
  U := (F.T x).M * F.L
  later i _ j h := by
    have hf := F.leading x i j (not_lt.mpr h.le)
    change ((F.T x).M * (1 : Matrix ι ι E) * F.L) i j = _ at hf
    rw [Matrix.mul_one] at hf
    rw [hf]
    exact dite_eq_right (ne_of_lt h)
  leading b i _ k := by
    have hf := F.leading x ⟨b,i⟩ ⟨b,k⟩ (lt_irrefl b)
    simpa [packets,blocks] using hf
  layer j _ := (F.T x).change F.L (F.regular x) j

#print axioms Move.lift
#print axioms Move.volume_trans
end ErdosWoods.Comparison.Orders.Filtration
