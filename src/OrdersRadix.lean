import OrdersCRT

/-!
# Implementing a run of independent residue steps

At the first step multiply the original value by the rational integer
p. All later digits are placed in mutually disjoint residue coordinates.
This gives a bounded representative system on any number field without
choosing generators of the prime ideals over p.
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open Real
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {p : ℕ} {ι : Type} [Fintype ι]

namespace Sites
variable (S : Sites K p ι)
  {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))


def digit (i : ι) (x : Res (S.place i)) := S.lift β (Pi.single i x)

theorem digitSelf (i : ι) (x : Res (S.place i)) :
    S.coord i (S.digit β i x) = x := by
  rw [digit,reduce,Pi.single_eq_same]

theorem digitOther {i j : ι} (h : i ≠ j) (x : Res (S.place j)) :
    S.coord i (S.digit β j x) = 0 := by
  rw [digit,reduce,Pi.single_eq_of_ne h]

def group (A : Finset ι) (x : ∀ i, Res (S.place i)) :=
  ∑ i ∈ A, S.digit β i (x i)

theorem groupRead (A : Finset ι) (x : ∀ i, Res (S.place i)) (i : ι) :
    S.coord i (S.group β A x) = if i ∈ A then x i else 0 := by
  have e : S.coord i (S.group β A x) = ∑ j ∈ A, S.coord i (S.digit β j (x j)) := by
    simp only [coord,group,Finset.smul_sum,map_sum]
  rw [e]
  split
  next h =>
    rw [Finset.sum_eq_single_of_mem i h (fun j _ e => S.digitOther β (Ne.symm e) (x j))]
    exact S.digitSelf β i (x i)
  next h =>
    exact Finset.sum_eq_zero fun j hj => S.digitOther β
      (fun e : i = j => h (e.symm ▸ hj)) (x j)

omit [Fintype ι] in
theorem bump (i : ι) (z x : 𝓞 K) : S.coord i (p*z+x) = S.coord i x := by
  rw [agree, add_sub_cancel_right]
  exact Ideal.mul_mem_right z _ (S.cast_mem i)

def stage (A : Finset ι) (z : 𝓞 K) (x : ∀ i, Res (S.place i)) :=
  if A.Nonempty then p*z + S.group β A x else z

def scale (p : ℕ) (A : Finset ι) (K : Type) [Field K] [NumberField K] : 𝓞 K :=
  if A.Nonempty then 1 else p

theorem stage_read {A : Finset ι} {i : ι} (h : i ∈ A) (z : 𝓞 K)
    (x : ∀ i, Res (S.place i)) : S.coord i (S.stage β A z x) = x i := by
  rw [stage,ite_eq_left (show A.Nonempty from ⟨_,h⟩),bump,groupRead,ite_eq_left h]

theorem advance {A B : Finset ι} (hd : Disjoint A B) (hb : B.Nonempty)
    (z : 𝓞 K) (x : ∀ i, Res (S.place i)) :
    S.stage β (A ∪ B) z x - scale p A K * S.stage β A z x = S.group β B x := by
  rw [stage,ite_eq_left (hb.mono Finset.subset_union_right),group,Finset.sum_union hd]
  rcases A.eq_empty_or_nonempty with rfl|ha
  · simp [stage,scale,group]
  rw [scale,ite_eq_left ha,one_mul,stage,ite_eq_left ha]
  unfold group
  abel

#print axioms stage_read
#print axioms advance
end Sites
end ErdosWoods.Comparison.Orders.Tree
