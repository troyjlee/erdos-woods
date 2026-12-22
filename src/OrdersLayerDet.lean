import OrdersPivotStep

/-!
# Determinant charge for a single active layer

After all lower orders are present, a square change of basis costs at
most the slot valuation of its determinant times the logarithmic band
width. This argument includes an empty active layer.
-/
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
open Transport Filter
variable {r : Type} [Fintype r] {D : Band}
variable {Q : BProbe L I (fun i => r → T.X i)}

theorem stack_bound {A B C : BProbe L I (fun i => r → T.X i)} {x y : ℝ}
    (h : C ≤ A ⊔ B) (ha : A.defect (Q ⊔ B) ≤ x) (hb : B.defect Q ≤ y) :
    C.defect Q ≤ (x+y) := by
  refine (defect_mono h le_rfl).trans ?_
  rw [defect] at ha hb ⊢
  rw [sup_comm B Q] at hb
  rw [sup_assoc,sup_comm B Q]
  linarith only [ha,hb]

private theorem change_fin (hs : s.1 ≤ b.shifts) (hj : 2*(j+1) ≤ b.n)
    (hg : g.On D) (C : Matrix (Fin n) (Fin n) P.R)
    (V : Fin n → r → P.R) (hc : P.ev s C.det ≠ 0)
    (h0 : ∀ i, read T I s j (V i) g ≤ Q)
    (h1 : ∀ i, read T I s (j+1) (combine (P:=P) (C i) V) g ≤ Q) :
    (Finset.univ.sup fun i => read T I s (j+1) (V i) g).defect Q ≤ P.w s C.det * D.width := by
  induction n with
  | zero =>
    rw [Matrix.det_isEmpty,P.w_one,zero_mul,show (Finset.univ : Finset (Fin 0)) = ∅ by decide,
      Finset.sup_empty,defect,bot_sup_eq,sub_self]
  | succ n ih =>
    obtain ⟨σ,f,hc',hz,hc'',he⟩ := pivot_cell C hc
    let A := C.submatrix σ id
    have hA : ∀ i, read T I s (j+1) (combine (P:=P) (A i) V) g ≤ Q := fun i => h1 (σ i)
    have hb := ih (reduced A f) (V ∘ Fin.succ) hc'' (fun i => h0 i.succ)
      (read_erase T I hs hj hz h0 hA)
    have ha := read_cost T I hs hj hg hc' ((h0 0).trans le_sup_left)
      (read_pivot T I (A:=A) (hA 0))
    rw [he,add_mul]
    apply stack_bound T I _ ha hb
    apply Finset.sup_le
    intro i _
    cases i using Fin.cases with
    | zero => exact le_sup_left
    | succ i =>
      exact le_sup_of_le_right (Finset.le_sup
        (f:=fun i : Fin n => read T I s (j+1) (V i.succ) g) (Finset.mem_univ i))

theorem change_cost {α : Type} [Fintype α] [DecidableEq α]
    (hs : s.1 ≤ b.shifts) (hj : 2*(j+1) ≤ b.n)
    (hg : g.On D) (C : Matrix α α P.R)
    (V : α → r → P.R) (hc : P.ev s C.det ≠ 0)
    (h0 : ∀ i, read T I s j (V i) g ≤ Q)
    (h1 : ∀ i, read T I s (j+1) (combine (P:=P) (C i) V) g ≤ Q) :
    (Finset.univ.sup fun i => read T I s (j+1) (V i) g).defect Q ≤ P.w s C.det * D.width := by
  let e := (Fintype.equivFin α).symm
  have he := Matrix.det_submatrix_equiv_self e C
  have h1e : ∀ i, read T I s (j+1) (combine (P:=P) (C.submatrix e e i) (V ∘ e)) g ≤ Q := by
    intro i
    convert h1 (e i) using 2
    exact e.sum_comp (fun a => C (e i) a • V a)
  rw [← he]
  refine le_trans ?_ (change_fin T I hs hj hg (C.submatrix e e) (V ∘ e)
    (by rwa [he]) (fun i => h0 (e i)) h1e)
  refine defect_mono (Finset.sup_le ?_) le_rfl
  intro i _
  obtain ⟨a,rfl⟩ := e.surjective i
  exact Finset.le_sup (f:=fun a => read T I s (j+1) ((V ∘ e) a) g) (Finset.mem_univ a)

#print axioms change_cost
end ErdosWoods.Comparison.Orders.Jet
