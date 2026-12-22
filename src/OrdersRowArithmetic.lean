import OrdersAmbient
import OrdersPivotCell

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

theorem read_add (s : Jets.Slot p K) (j : ℕ) (g : Strip b) (x y : r → P.R) :
    read T I s j (x+y) g ≤ read T I s j x g ⊔ read T I s j y g := by
  unfold read
  refine le_trans ?_ (pull_add_le (T.jet I s j g) (row T.C x) (row T.C y))
  refine le_of_eq (pull_congr _ ?_)
  filter_upwards [eventually_all.mpr (fun a => T.C.add (x a) (y a))] with i hi v
  simp only [Pi.add_apply,AddMonoidHom.add_apply,row_apply,hi,add_mul,Finset.sum_add_distrib]

theorem read_smul (s : Jets.Slot p K) (j : ℕ) (g : Strip b) (c : P.R) (x : r → P.R) :
    read T I s j (c • x) g = (T.C.star c (T.jet I s j g)).pull (row T.C x) := by
  rw [read,Coeff.star,pull_pull]
  refine pull_congr _ ?_
  filter_upwards [eventually_all.mpr (fun a => T.C.mul c (x a))] with i hi v
  rw [row_apply,AddMonoidHom.comp_apply,row_apply]
  simp only [Pi.smul_apply,smul_eq_mul,hi,mul_assoc,← Finset.mul_sum]
  rfl

theorem read_smul_le (s : Jets.Slot p K) (j : ℕ) (g : Strip b) (c : P.R) (x : r → P.R) :
    read T I s j (c • x) g ≤ read T I s j x g := by
  rw [read_smul]
  exact pull_mono _ (T.C.star_le (T.stable_jet I _ _ _) _)

theorem read_sub (s : Jets.Slot p K) (j : ℕ) (g : Strip b) (x y : r → P.R) :
    read T I s j (x-y) g ≤ read T I s j x g ⊔ read T I s j y g := by
  rw [sub_eq_add_neg,← neg_one_smul P.R y]
  exact (read_add T I s j g _ _).trans (sup_le_sup le_rfl (read_smul_le T I s j g _ _))

theorem read_zero (s : Jets.Slot p K) (j : ℕ) (g : Strip b) :
    read T I s j (0 : r → P.R) g = ⊥ :=
  kill_row T.C _ _ (fun _ => T.C.star_zero _)

theorem read_sum {α : Type} (S : Finset α) (x : α → r → P.R)
    (h : ∀ a ∈ S, read T I s j (x a) g ≤ Q) :
    read T I s j (∑ a ∈ S, x a) g ≤ Q := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty,read_zero]; exact bot_le
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (read_add T I s j g _ _).trans (sup_le (h a (Finset.mem_insert_self ..))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

theorem value_lower (hs : s.1 ≤ b.shifts) (hj : 2*(j+1) ≤ b.n)
    {c : P.R} (hc : P.ev s c = 0) (x : r → P.R) (g : Strip b) :
    read T I s (j+1) (c • x) g ≤ read T I s j x g := by
  rw [read_smul,read]
  apply pull_mono
  rw [← lower T I s (by omega : j < b.n)]
  exact T.C.star_anti (T.stable_jet I _ _ _) ((P.ker s c).mp hc)

#print axioms value_lower
end ErdosWoods.Comparison.Orders.Jet
