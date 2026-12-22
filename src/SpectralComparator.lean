import SpectralSigned

/-!
# Simultaneous minimum and maximum of arbitrary scalar orders

The two output vectors carry all pointwise minima and maxima.
The permutation that matches the two input levels may differ from
one coordinate to the next. Each auxiliary line still has its own
scalar leading coefficient one.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration.Comparator
open Finset Matrix
open Sum (inl inr)
open scoped Classical
variable {E : Type} [Field E] {ι X : Type} [Fintype ι] (q f : ι → ℕ)

def perm : Equiv.Perm (ι ⊕ ι) where
  toFun := Sum.elim (fun i => if q i ≤ f i then inl i else inr i)
    (fun i => if q i ≤ f i then inr i else inl i)
  invFun := Sum.elim (fun i => if q i ≤ f i then inl i else inr i)
    (fun i => if q i ≤ f i then inr i else inl i)
  left_inv := by rintro (i|i) <;> by_cases h : q i ≤ f i <;> simp [h]
  right_inv := by rintro (i|i) <;> by_cases h : q i ≤ f i <;> simp [h]

def lo (i : ι) := min (q i) (f i)
def hi (i : ι) := max (q i) (f i)

variable (E) in
def mask : Matrix ι ι E := diagonal (fun i => if q i ≤ f i then 0 else 1)

variable (E) in
def compare : Adapted E (Sum.elim q f) (Sum.elim (lo q f) (hi q f)) where
  e := perm q f
  order := by
    rintro (i|i) <;> by_cases h : q i ≤ f i
    · simp [perm,h,lo]
    · simp [perm,h,hi,max_eq_left (not_le.mp h).le]
    · simp [perm,h,hi]
    · simp [perm,h,lo,min_eq_right (not_le.mp h).le]
  M := fromBlocks 1 1 (-(mask E q f)) (1 - mask E q f)
  higher := by
    rintro (i|i) (j|j) h <;> by_cases he : i = j
    · subst j
      exact False.elim ((min_le_left _ _).not_gt h)
    · exact Matrix.one_apply_ne he
    · subst j
      exact False.elim ((min_le_right _ _).not_gt h)
    · exact Matrix.one_apply_ne he
    · subst j
      have hh : q i ≤ f i := by
        change q i < max (q i) (f i) at h
        omega
      simp [mask,hh]
    · simp [mask,he]
    · subst j
      have hh : ¬q i ≤ f i := by
        change f i < max (q i) (f i) at h
        omega
      simp [mask,hh]
    · simp [mask,he]

def early : ι ⊕ ι → Prop := Sum.elim (fun i => q i ≤ f i) (fun i => ¬q i ≤ f i)

variable (E) in
theorem unit : (compare E q f).UnitVolume := by
  apply Adapted.signed _ (early q f)
  · rintro (i|i) <;> by_cases h : q i ≤ f i <;> simp [compare,perm,h,mask]
  · rintro (i|i) (j|j) he h
    all_goals
      by_cases hij : i = j
      · subst j
        by_cases hp : q i ≤ f i <;> simp [compare,perm,hp,mask,early] at he h ⊢ <;> omega
      · by_cases hp : q i ≤ f i <;> simp [compare,perm,hp,mask,hij] at h

#print axioms unit
end ErdosWoods.Comparison.Orders.Filtration.Comparator
