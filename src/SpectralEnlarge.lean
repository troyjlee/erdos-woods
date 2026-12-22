import OrdersFiltration
import SpectralProducts

/-!
# Scale active packet rows and adjoin arbitrary rows of order zero

The rescaling changes the determinant at level j by the inverse product
of just the multipliers active at that level. The extra rows are absent
at every positive level.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Matrix Finset NumberField
open scoped Classical

variable {E : Type} [Field E] {γ τ ι R : Type} [Fintype γ] [Fintype τ]
  {L : γ → R → E} {q : γ → ℕ} {o : ι → ℕ} {V : ι → R → E}
  {j : ℕ} {a : γ → E} {Y : γ ⊕ τ → R → E}

def padded (q : γ → ℕ) : γ ⊕ τ → ℕ := Sum.elim q (fun _ => 0)

omit [Fintype γ] [Fintype τ] in
def activeLeft (q : γ → ℕ) (hj : 0 < j) : Active (padded (τ:=τ) q) j ≃ Active q j where
  toFun
    | ⟨.inl i,h⟩ => ⟨i,h⟩
    | ⟨.inr _,h⟩ => False.elim (hj.not_ge h)
  invFun i := ⟨.inl i.val,i.property⟩
  left_inv := by
    rintro ⟨i|i,h⟩
    · rfl
    · exact (hj.not_ge h).elim
  right_inv _ := rfl

namespace Change
variable (C : Change L q o V j)

def shifted (a : γ → E) :=
  C.C * diagonal (fun i : Active q j => (a i.val)⁻¹)

theorem shifted_det (a : γ → E) :
    (C.shifted a).det = C.C.det * (∏ i : Active q j, a i.val)⁻¹ := by
  rw [shifted,det_mul,det_diagonal,prod_inv_distrib]

def enlarge (hj : 0 < j) (ha : ∀ i, a i ≠ 0)
    (hY : ∀ i k, Y (.inl i) k = a i * L i k) : Change Y (padded q) o V j where
  e := (activeLeft _ hj).trans C.e
  C := (C.shifted a).submatrix (activeLeft q hj) (activeLeft q hj)
  ne := by
    let : DecidableEq (γ ⊕ τ) := Classical.typeDecidableEq _
    rw [det_submatrix_equiv_self,C.shifted_det]
    exact mul_ne_zero C.ne (inv_ne_zero (prod_ne_zero_iff.mpr fun i _ => ha _))
  row := by
    intro i k
    rw [Equiv.trans_apply,C.row]
    let e := activeLeft (τ:=τ) q hj
    refine Fintype.sum_equiv e.symm _ _ fun l => ?_
    change _ = C.shifted a (e i) (e (e.symm l)) * Y (.inl l.val) k
    rw [e.apply_symm_apply,hY,shifted,Matrix.mul_diagonal,mul_assoc,
      ←mul_assoc (a l.val)⁻¹,inv_mul_cancel₀ (ha _),one_mul]

theorem enlarge_det (hj : 0 < j) (ha : ∀ i, a i ≠ 0)
    (hY : ∀ i k, Y (.inl i) k = a i * L i k) :
    (C.enlarge hj ha hY).C.det = C.C.det * (∏ i : Active q j, a i.val)⁻¹ := by
  rw [enlarge,det_submatrix_equiv_self,C.shifted_det]

end Change
namespace Lift
open ErdosWoods.Comparison.Orders.Symmetric (Pairing)
variable {β : Type} [Fintype β] [LinearOrder β] {N : β → ℕ}
  {X : γ → Column N → E} {M : β → Pairing E} {u : Column N → ℕ}
  {c : E} (H : Lift X q u M c)
  {Z : γ ⊕ τ → Column N → E}

def enlarge (ha : ∀ i, a i ≠ 0)
    (hZ : ∀ i k, Z (.inl i) k = a i * X i k) : Lift Z (padded q) u M c where
  nonzero := H.nonzero
  U := H.U
  later := H.later
  leading := H.leading
  layer j hj := (H.layer j hj).enlarge hj ha hZ

def volume (n : ℕ) : E :=
  ∏ j ∈ range n, (H.layer (j+1) j.succ_pos).C.det

theorem enlarge_volume (ha : ∀ i, a i ≠ 0)
    (hZ : ∀ i k, Z (.inl i) k = a i * X i k)
    {n : ℕ} (hn : ∀ i, q i ≤ n) :
    (H.enlarge ha hZ).volume n = H.volume n * (∏ i, a i ^ q i)⁻¹ := by
  let : DecidableEq (γ ⊕ τ) := Classical.typeDecidableEq _
  rw [volume,volume,←Clip.BasisData.repeats a q n hn,← prod_inv_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  change ((H.layer _ _).enlarge j.succ_pos ha hZ).C.det = _
  rw [Change.enlarge,det_submatrix_equiv_self,Change.shifted_det]

end Lift
#print axioms Lift.enlarge_volume
end ErdosWoods.Comparison.Orders.Filtration
