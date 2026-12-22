import OrdersEliminate
import OrdersRelease

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {j : ℕ} {s : Jets.Slot p K} {g : Strip b}
open ErdosWoods.Comparison.Orders.Filtration
open scoped Classical
variable {n : ℕ}

/-- A row pivot can be performed integrally over the period ring when
only equality at the given slot is needed. -/
theorem pivot_cell (C : Matrix (Fin (n+1)) (Fin (n+1)) P.R)
    (hne : P.ev s C.det ≠ 0) :
    ∃ (σ : Equiv.Perm (Fin (n+1))) (f : Fin (n+1) → P.R),
      let A := C.submatrix σ id
      P.ev s (A 0 0) ≠ 0 ∧
      (∀ i : Fin n, P.ev s (A i.succ 0 - f i.succ * A 0 0) = 0) ∧
      P.ev s (reduced A f).det ≠ 0 ∧
      P.w s C.det = P.w s (A 0 0) + P.w s (reduced A f).det := by
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖P.ev s (C i 0)‖) Finset.univ_nonempty
  let σ := Equiv.swap 0 a
  let A := C.submatrix σ id
  have hp : ∀ i, ‖P.ev s (A i 0)‖ ≤ ‖P.ev s (A 0 0)‖ := by
    intro i
    simpa only [A,Matrix.submatrix_apply,id_eq,σ,Equiv.swap_apply_left] using
      ha (σ i) (Finset.mem_univ _)
  have hdet : ‖P.ev s A.det‖ = ‖P.ev s C.det‖ := by
    rw [show A = C.submatrix σ id from rfl, Matrix.det_permute]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> rw [h] <;> simp
  have hn : P.ev s A.det ≠ 0 := norm_ne_zero_iff.mp (hdet ▸ norm_ne_zero_iff.mpr hne)
  have h0 : P.ev s (A 0 0) ≠ 0 := by
    intro hh
    apply hn
    rw [RingHom.map_det]
    apply Matrix.det_eq_zero_of_column_eq_zero 0
    intro i
    exact norm_le_zero_iff.mp ((hp i).trans_eq (by rw [hh,norm_zero]))
  let f := fun i => P.teich s.1 (P.ev s (A i 0) / P.ev s (A 0 0))
  have hf (i : Fin n) : P.ev s (A i.succ 0 - f i.succ * A 0 0) = 0 := by
    have hu : ‖P.ev s (A i.succ 0) / P.ev s (A 0 0)‖ ≤ 1 := by
      rw [norm_div,div_le_one (norm_pos_iff.mpr h0)]
      exact hp _
    have he : P.ev s (f i.succ) = _ := P.ev_teich s.1 s.2 _ hu
    rw [map_sub,map_mul,he,div_mul_cancel₀ _ h0,sub_self]
  have he := reduced_det (P.ev s) A f hf
  have hn' : P.ev s (reduced A f).det ≠ 0 := by
    intro hz
    exact hn (he.trans (by rw [hz,mul_zero]))
  refine ⟨σ,f,h0,hf,hn',?_⟩
  rw [← P.w_mul h0 hn']
  unfold Prism.w
  rw [map_mul,← he,hdet]

#print axioms pivot_cell
end ErdosWoods.Comparison.Orders.Jet
