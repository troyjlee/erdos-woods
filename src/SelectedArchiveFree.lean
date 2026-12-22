import OrdersRebate

/-! # Splicing a reserve already present in the mixed test

The construction of `OrdersSwap.combine` works with distinct inner and
outer reserves. Here the mixed test supplies the full archive by itself,
so the second input has no fresh test on it.
-/


set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Jet
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone ProbeCalculus Jets WindowPrice
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Matrix Classical
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame Z.series P b} {W : World Z.series}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
open ProbeCalculus.BProbe Transport
variable {α γ J : Type} {R : Panels (v := v) P α}
open SpectralBound
open FlagOverlap (Gets gets_bot gets_sup gets_pull gets_all)
variable {c : Cut} {d H : ℝ}
variable {r : Type} [Fintype r] [Fintype γ]
variable {q m M N : ℕ} [NeZero q] [NeZero m] [NeZero M] [NeZero N]
open Discount

variable {B : Exchange A} {S V : Test K A}

theorem Rebate.free [Z.WindowLaws] {ι : Type} [Fintype ι] {E : Test K A}
    {D : ℝ} (h : B.Restores S 0 E Z D) (hb : B.Recovered S 0 Z (V.read Z))
    (extra : ι → Test K A) (price gain : ι → ℝ)
    (hs : ∀ i, Rebate B S 0 Z (extra i) (price i) (gain i)) :
    Z.testPrice.cost E + Z.testPrice.cost (V + ∑ i, extra i) +
      ((∑ i, gain i) - (∑ i, price i)) ≤
      Z.testPrice.cost S := by
  unfold Rebate at hs
  choose P hp hc using hs
  let D₀ : Splice Z E (V + ∑ i, extra i) S 0 (∑ i, price i) (∑ i, gain i) :=
    { swap := B.swap
      iso := B.iso
      probe := V.read Z ⊔ Finset.univ.sup P
      extra := Read.tap (up D) (fun _ => id)
      signal := h.le
      reserve := by
        apply Exchange.Recovered.le
        intro W z hz
        rw [World.sees_sup,World.sees_finset_sup]
        exact ⟨hb W z hz,hz.assigned.2,fun i _ => hp i W z hz⟩
      upgrade := by
        rw [← Finset.sum_sub_distrib,Test.read_add,Test.read_sum,sup_comm]
        refine (Afford.sum ?_).attach.mono (sup_le_sup le_rfl le_sup_left) le_rfl
        intro i
        exact (hc i).mono le_rfl (le_sup_of_le_right (Finset.le_sup (f:=P) (Finset.mem_univ i))) }
  have hzero : Z.testPrice.cost (0 : Test K A) ≤ 0 := by
    rw [← Asymptotic.const_le (u:=Z.U),Z.const_testPrice]
    simp
  exact D₀.price.trans (add_le_of_nonpos_right hzero)

#print axioms Rebate.free
end ErdosWoods.Comparison.Orders.Jet
