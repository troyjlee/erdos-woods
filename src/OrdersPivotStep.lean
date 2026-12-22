import OrdersReleaseMultiplier

/-! Pivot and residual rows in a single change of basis. -/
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

variable {α : Type} [Fintype α]

def combine (c : α → P.R) (V : α → r → P.R) : r → P.R :=
  ∑ i, c i • V i

variable {A : Matrix (Fin (n+1)) (Fin (n+1)) P.R}
variable {V : Fin (n+1) → r → P.R} {f : Fin (n+1) → P.R}

theorem combine_carve (i : Fin n) :
    combine (P:=P) ((reduced A f) i) (V ∘ Fin.succ) =
      combine (P:=P) (A i.succ) V - f i.succ • combine (P:=P) (A 0) V -
        (A i.succ 0 - f i.succ * A 0 0) • V 0 := by
  simp only [combine,Fin.sum_univ_succ,smul_add,Finset.smul_sum,← mul_smul,
    sub_smul,Finset.sum_sub_distrib,Function.comp_apply,reduced,Matrix.of_apply]
  abel

theorem read_erase (hs : s.1 ≤ b.shifts) (hj : 2*(j+1) ≤ b.n)
    (hz : ∀ i : Fin n, P.ev s (A i.succ 0 - f i.succ * A 0 0) = 0)
    (h0 : ∀ i, read T I s j (V i) g ≤ Q)
    (h1 : ∀ i, read T I s (j+1) (combine (P:=P) (A i) V) g ≤ Q)
    (i : Fin n) :
    read T I s (j+1) (combine (P:=P) (reduced A f i) (V ∘ Fin.succ)) g ≤ Q := by
  rw [combine_carve]
  refine (read_sub T I s _ _ _ _).trans (sup_le ?_
    ((value_lower T I hs hj (hz i) (V 0) g).trans (h0 0)))
  exact (read_sub T I s _ _ _ _).trans (sup_le (h1 _)
    ((read_smul_le T I s _ _ _ _).trans (h1 _)))

theorem read_pivot (h1 : read T I s (j+1) (combine (P:=P) (A 0) V) g ≤ Q) :
    read T I s (j+1) (A 0 0 • V 0) g ≤
      Q ⊔ Finset.univ.sup (fun i : Fin n => read T I s (j+1) (V i.succ) g) := by
  have he : A 0 0 • V 0 = combine (P:=P) (A 0) V -
      ∑ i : Fin n, A 0 i.succ • V i.succ := by rw [combine,Fin.sum_univ_succ,add_sub_cancel_right]
  rw [he]
  refine (read_sub T I s _ _ _ _).trans (sup_le_sup h1 ?_)
  exact read_sum T I _ _ (fun i hi => (read_smul_le T I s _ _ _ _).trans
    (Finset.le_sup (f := fun i : Fin n => read T I s (j+1) (V i.succ) g) hi))

#print axioms read_erase
#print axioms read_pivot
end ErdosWoods.Comparison.Orders.Jet
