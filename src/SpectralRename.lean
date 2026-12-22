import SpectralExchangeVolume

/-!
# Regrouping the packet and block coordinates

Only the names of the rows change. In particular the measured
determinant of every active level is unchanged, including its sign.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Matrix
open scoped Classical
variable {E : Type} [Field E] {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
  {X : Type}
variable {μ : Type} [Fintype μ]
  {q : ι → ℕ} {o : κ → ℕ} {f : ν → ℕ} {g : μ → ℕ}
open Sum (inl inr)

namespace Adapted

def rename (T : Adapted E q o) (i : ν ≃ ι) (k : μ ≃ κ)
    (hi : ∀ a, f a = q (i a)) (hk : ∀ a, g a = o (k a)) : Adapted E f g where
  e := i.trans (T.e.trans k.symm)
  order a := by simp [hi,hk,T.order]
  M := T.M.submatrix k i
  higher a b h := T.higher _ _ (by rwa [hi,hk] at h)

omit [Fintype κ] [Fintype μ] in
theorem volume_rename (T : Adapted E q o) (i : ν ≃ ι) (k : μ ≃ κ)
    (hi : ∀ a, f a = q (i a)) (hk : ∀ a, g a = o (k a)) (j : ℕ) :
    (T.rename i k hi hk).volume j = T.volume j := by
  let e : Active f j ≃ Active q j := i.subtypeEquiv (by intro a; rw [hi])
  have he : (T.rename i k hi hk).minor j = (T.minor j).submatrix e e := by
    ext a b
    change T.M (k (k.symm _)) (i b.val) = _
    rw [Equiv.apply_symm_apply]
    rfl
  rw [volume,he,det_submatrix_equiv_self]
  rfl

end Adapted

structure Scene.Names (A : Scene E X ι) (C : Scene E X ν) (i : ν ≃ ι) : Prop where
  order : ∀ x a, C.order x a = A.order x (i a)
  rows : ∀ x, C.rows x = (A.rows x).submatrix i i

namespace Move
variable {A : Scene E X ι} {B : Scene E X κ} {C : Scene E X ν} {D : Scene E X μ}
  {R : κ → κ → Prop} {S : μ → μ → Prop} (F : Move A B R)
  {i : ν ≃ ι} {k : μ ≃ κ}
  (hi : A.Names C i) (hk : B.Names D k) (hs : ∀ a b, R (k a) (k b) → S a b)

def rename : Move C D S where
  L := F.L.submatrix i k
  T x := (F.T x).rename i k (hi.order x) (hk.order x)
  regular x j := by
    rw [Adapted.volume_rename]
    exact F.regular x j
  leading x a b he := by
    rw [hi.rows,hk.rows]
    change ((F.T x).M.submatrix k i * (A.rows x).submatrix i i * F.L.submatrix i k) a b = _
    rw [submatrix_mul_equiv, submatrix_mul_equiv]
    exact F.leading x (k a) (k b) fun h => he (hs a b h)

omit [Fintype κ] [Fintype μ] in
theorem volume_rename (x : X) (j : ℕ) :
    ((F.rename hi hk hs).T x).volume j = (F.T x).volume j :=
  Adapted.volume_rename (F.T x) i k (hi.order x) (hk.order x) j

#print axioms volume_rename
end Move
end ErdosWoods.Comparison.Orders.Filtration
