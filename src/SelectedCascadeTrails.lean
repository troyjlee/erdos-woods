import SelectedCascadeFrozen
/-! Adjacent hops and the view of the roots of all columns. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open scoped Matrix.Norms.L2Operator
open Matrix
namespace Jacobi
variable {D : Type} [Fintype D]

namespace Trail
variable {N : ℕ}
abbrev Point (D : Type) (N : ℕ) := D × Fin (N+1)
abbrev Hop (D : Type) (N : ℕ) := D × Fin N

def root (i : D) : Point D N := (i,0)
def tip (i : D) : Point D N := (i,Fin.last N)
def src (e : Hop D N) : Point D N := (e.1,e.2.castSucc)
def dst (e : Hop D N) : Point D N := (e.1,e.2.succ)

theorem split_in {M : Type} [AddCommMonoid M] (f : Point D N → M) :
    ∑ i, f i = (∑ d, f (root d)) + ∑ e : Hop D N, f (dst e) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,← sum_add_distrib]
  exact sum_congr rfl fun d _ => Fin.sum_univ_succ (fun j => f (d,j))

theorem split_out {M : Type} [AddCommMonoid M] (f : Point D N → M) :
    ∑ i, f i = (∑ e : Hop D N, f (src e)) + ∑ d, f (tip d) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,← sum_add_distrib]
  exact sum_congr rfl fun d _ => Fin.sum_univ_castSucc (fun j => f (d,j))

omit [Fintype D] in
@[simp] theorem dst_ne_root (e : Hop D N) (d : D) : dst e ≠ root d := by
  simp [dst,root,Prod.mk.injEq,Fin.succ_ne_zero]

omit [Fintype D] in
@[simp] theorem src_ne_tip (e : Hop D N) (d : D) : src e ≠ tip d := by
  simp [src,tip,Prod.mk.injEq,Fin.castSucc_ne_last]

omit [Fintype D] in
theorem hop_cases {P : Point D N → Prop} (hr : ∀ d, P (root d)) (hs : ∀ e, P (dst e)) :
    ∀ i, P i := by
  rintro ⟨d,j⟩
  exact Fin.cases (motive := fun j => P (d,j)) (hr d) (fun i => hs (d,i)) j

omit [Fintype D] in
theorem tip_cases {P : Point D N → Prop} (ht : ∀ d, P (tip d)) (hs : ∀ e, P (src e)) :
    ∀ i, P i := by
  rintro ⟨d,j⟩
  exact Fin.lastCases (motive := fun j => P (d,j)) (ht d) (fun i => hs (d,i)) j

variable {R : Type} [CommRing R]

def move (a : Hop D N → R) : Matrix (Point D N) (Point D N) R :=
  of fun i j => Fin.lastCases 0
    (fun k => if (i.1,k.succ) = j then a (i.1,k) else 0) i.2

def heads (b : D → R) : Matrix D (Point D N) R :=
  of fun d j => if root d = j then b d else 0

variable (a : Hop D N → R) (b : D → R)
open scoped Classical

omit [Fintype D] in
@[simp] theorem move_tip (d : D) (j) : move a (tip d) j = 0 := by simp [tip,move]
omit [Fintype D] in
@[simp] theorem move_src (e : Hop D N) (j) :
    move a (src e) j = if dst e = j then a e else 0 := by
  simp [move,src,dst]
  congr 1

omit [Fintype D] in
@[simp] theorem dst_eq (e f : Hop D N) : dst e = dst f ↔ e = f := by
  obtain ⟨_,_⟩ := e
  obtain ⟨_,_⟩ := f
  simp [dst,Fin.succ_inj]

theorem move_apply (x) (e) :
    (move a *ᵥ x) (src e) = a e * x (dst e) := by
  simp [mulVec,dotProduct,ite_mul]

@[simp] theorem last_apply (x) (d) : (move a *ᵥ x) (tip d) = 0 := by
  simp [mulVec,dotProduct]

theorem back_apply (x) (e) :
    (move a)ᵀ.mulVec x (dst e) = a e * x (src e) := by
  simp only [mulVec,dotProduct,split_out,transpose_apply]
  simp [ite_mul]

@[simp] theorem first_apply (x) (d) : (move a)ᵀ.mulVec x (root d) = 0 := by
  simp only [mulVec,dotProduct,split_out,transpose_apply]
  simp

@[simp] theorem heads_apply (x) (d : D) : (heads (N:=N) b *ᵥ x) d = b d * x (root d) := by
  simp [mulVec,dotProduct,heads,ite_mul]

@[simp] theorem root_apply (x) (d) : (heads (N:=N) b)ᵀ.mulVec x (root d) = b d * x d := by
  simp [mulVec,dotProduct,heads,ite_mul,root]

@[simp] theorem skip_apply (x) (e : Hop D N) : (heads b)ᵀ.mulVec x (dst e) = 0 := by
  simp [mulVec,dotProduct,heads,root,dst,Ne.symm (Fin.succ_ne_zero _)]

end Trail
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
