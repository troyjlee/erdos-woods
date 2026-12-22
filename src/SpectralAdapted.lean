import OrdersFiltration

/-!
# Changing adapted bases while preserving every order level

The matching records the order multiset. A single matrix works on
all levels, so its active minor gives the actual determinant paid in
the finite-place comparison. The matching fixes the sign.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Matrix
open scoped Classical
variable {E : Type} [Field E] {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
  {q : ι → ℕ} {o : κ → ℕ} {a : ν → ℕ}

structure Match (q : ι → ℕ) (o : κ → ℕ) where
  e : ι ≃ κ
  order : ∀ i, o (e i) = q i

namespace Match
def trans (f : Match q o) (g : Match o a) : Match q a where
  e := f.e.trans g.e
  order i := (g.order _).trans (f.order i)

def active (f : Match q o) (j : ℕ) : Active q j ≃ Active o j :=
  f.e.subtypeEquiv (fun i => by rw [f.order])
end Match

/-- `M` expresses the new rows as combinations of the old rows. -/
structure Adapted (E : Type) [Field E] (q : ι → ℕ) (o : κ → ℕ) extends Match q o where
  M : Matrix κ ι E
  higher : ∀ i k, q k < o i → M i k = 0

namespace Adapted
variable (T : Adapted E q o) (U : Adapted E o a)

def minor (j : ℕ) : Matrix (Active q j) (Active q j) E :=
  T.M.submatrix (fun i => T.e i.val) Subtype.val

def volume (j : ℕ) := (T.minor j).det

def Regular : Prop := ∀ j : ℕ, T.volume j ≠ 0

def trans : Adapted E q a where
  toMatch := T.toMatch.trans U.toMatch
  M := U.M * T.M
  higher i k h := by
    rw [mul_apply]
    refine sum_eq_zero fun l _ => ?_
    rcases lt_or_ge (o l) (a i) with h'|h'
    · rw [U.higher i l h', zero_mul]
    · rw [T.higher l k (h.trans_le h'), mul_zero]

omit [Fintype ν] in
theorem minor_trans (j : ℕ) :
    (T.trans U).minor j =
      (U.minor j).submatrix (T.active j) (T.active j) * T.minor j := by
  ext i k
  change (U.M * T.M) (U.e (T.e i.val)) k.val = _
  rw [mul_apply,mul_apply]
  rw [← Equiv.sum_comp (T.active j).symm]
  rw [← sum_filter_of_ne (p := fun l => j ≤ o l) (fun l _ h => ?_)]
  · rw [sum_subtype _ (by simp : ∀ l, l ∈ univ.filter (fun l => j ≤ o l) ↔ j ≤ o l)]
    refine sum_congr rfl fun l _ => ?_
    simp only [submatrix_apply, Equiv.apply_symm_apply]
    change _ = _ * T.M (T.e (T.e.symm l.val)) k.val
    rw [Equiv.apply_symm_apply]
    rfl
  · by_contra he
    have hh : o l < a (U.e (T.e i.val)) := by
      rw [U.order, T.order]
      exact (lt_of_not_ge he).trans_le i.property
    exact h (by rw [U.higher _ l hh,zero_mul])

omit [Fintype ν] in
theorem volume_trans (j : ℕ) :
    (T.trans U).volume j = U.volume j * T.volume j := by
  unfold volume
  rw [minor_trans,det_mul,det_submatrix_equiv_self]

omit [Fintype ν] in
theorem Regular.trans {T : Adapted E q o} {U : Adapted E o a}
    (hT : T.Regular) (hU : U.Regular) : (T.trans U).Regular := by
  intro j
  rw [volume_trans]
  exact mul_ne_zero (hU j) (hT j)

def change {τ : Type} (L : Matrix ι τ E) (h : T.Regular) (j : ℕ) :
    Change L q o (T.M * L) j where
  e := T.active j
  C := T.minor j
  ne := h j
  row i b := by
    change (T.M * L) (T.e i.val) b = _
    rw [mul_apply, ← sum_filter_of_ne (p := fun l => j ≤ q l) (fun l _ hl => ?_)]
    · rw [sum_subtype _ (by simp : ∀ l, l ∈ univ.filter (fun l => j ≤ q l) ↔ j ≤ q l)]
      rfl
    · by_contra he
      apply hl
      rw [T.higher _ l (by rw [T.order]; exact (lt_of_not_ge he).trans_le i.property),zero_mul]

def identity (E : Type) [Field E] (q : ι → ℕ) : Adapted E q q where
  e := Equiv.refl ι
  order _ := rfl
  M := 1
  higher i k h := one_apply_ne (fun e => by subst k; exact lt_irrefl _ h)

@[simp] theorem volume_identity (j : ℕ) : (identity E q).volume j = 1 := by
  have h : (identity E q).minor j = 1 := by
    ext i k
    simp [minor,identity,one_apply,Subtype.ext_iff]
  rw [volume,h,det_one]

#print axioms volume_trans
end Adapted
end ErdosWoods.Comparison.Orders.Filtration
