import OrdersFiltration

/-!
# Eliminating a column modulo a valuation ideal

The cancelling coefficients need only make the first column zero under
the evaluation map. This lets us lift integral coefficients without
making any divisions in the coefficient ring of the probe.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Classical
variable {R : Type*} [CommRing R] {β γ : Type} [Fintype γ] [LinearOrder β]
variable {N : β → ℕ}
open Matrix
variable {S : Type*} [CommRing S]
variable {n : ℕ}

def reduced (C : Matrix (Fin (n+1)) (Fin (n+1)) R) (f : Fin (n+1) → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i k => C i.succ k.succ - f i.succ * C 0 k.succ

private def clear (C : Matrix (Fin (n+1)) (Fin (n+1)) R) (f : Fin (n+1) → R)
    (s : Finset (Fin (n+1))) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of fun i k => if i ∈ s then C i k - f i * C 0 k else C i k

private theorem clear_det (C : Matrix (Fin (n+1)) (Fin (n+1)) R) (f : Fin (n+1) → R)
    (s : Finset (Fin (n+1))) (h : 0 ∉ s) :
    (clear C f s).det = C.det := by
  induction s using Finset.induction_on with
  | empty =>
    have e : clear C f ∅ = C := by ext; simp [clear]
    rw [e]
  | @insert i s hi ih =>
    have h0 : 0 ∉ s := fun h' => h (Finset.mem_insert_of_mem h')
    have hn : i ≠ 0 := fun h' => h (by simp [h'])
    have e : clear C f (insert i s) = (clear C f s).updateRow i
        (clear C f s i + (-f i) • clear C f s 0) := by
      ext j k
      by_cases hj : j = i
      · subst j
        simp [clear,hi,h0,sub_eq_add_neg]
      · simp [clear,hj]
    rw [e,Matrix.det_updateRow_add_smul_self _ hn,ih h0]

theorem reduced_det (φ : R →+* S) (C : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (f : Fin (n+1) → R) (h : ∀ i : Fin n, φ (C i.succ 0 - f i.succ * C 0 0) = 0) :
    φ C.det = φ (C 0 0) * φ (reduced C f).det := by
  let s := Finset.univ.erase (0 : Fin (n+1))
  have h0 : 0 ∉ s := Finset.notMem_erase _ _
  let A := (clear C f s).map φ
  have hA : A 0 0 = φ (C 0 0) := by simp [A,clear,h0]
  have hB : ∀ i : Fin n, A i.succ 0 = 0 := by
    intro i
    simpa [A,clear,s] using h i
  have hC : A.submatrix Fin.succ Fin.succ = (reduced C f).map φ := by
    ext i j
    simp [A,clear,s,reduced]
  rw [← clear_det C f s h0, RingHom.map_det, RingHom.map_det]
  change A.det = _
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ,Finset.sum_eq_zero
    (fun i _ => by rw [hB i,mul_zero,zero_mul]),add_zero,hA]
  simp [hC]

#print axioms reduced_det
end ErdosWoods.Comparison.Orders.Filtration
