import OrdersStageMass
import OrdersB4

/-! # Reindex a family of channels as the slot filtration of its packet -/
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
variable {n : ℕ}

namespace Channels
variable (U : Channels R γ J) [Fintype γ]
open ErdosWoods.Comparison.Orders.Filtration
variable {β : Type} [LinearOrder β] [Fintype β] {N : β → ℕ}
variable {E : γ → Column N → 𝓞 K}
variable {S : α → Finset (Jets.Slot v.resPrime K)} {t : α → ℝ}


def orderAt (a : α) (s : Jets.Slot v.resPrime K) (i : γ) :=
  ∑ j ∈ U.index a i, if U.slot j = s then U.depth a i j else 0

omit [Fintype γ] in
theorem at_slot {a : α} (ha : a ∈ R.parts) {i : γ} {j : J} (hj : j ∈ U.index a i) :
    U.orderAt a (U.slot j) i = U.depth a i j := by
  rw [orderAt,Finset.sum_eq_single_of_mem j hj,ite_eq_left rfl]
  exact fun k hk h => ite_eq_right (fun e => h (U.inj a ha i hk hj e))

omit [Fintype γ] in
theorem order_bound {a : α} (ha : a ∈ R.parts)
    (hn : ∀ i, ∀ j ∈ U.index a i, U.depth a i j ≤ n)
    (s : Jets.Slot v.resPrime K) (i : γ) : U.orderAt a s i ≤ n := by
  by_cases h : ∃ j ∈ U.index a i, U.slot j = s
  · obtain ⟨j,hj,rfl⟩ := h
    rw [U.at_slot ha hj]
    exact hn i j hj
  · rw [orderAt,Finset.sum_eq_zero (fun j hj => ite_eq_right (fun e => h ⟨j,hj,e⟩))]
    exact Nat.zero_le _

theorem order_area {a : α} {S : Finset (Jets.Slot v.resPrime K)}
    (hs : ∀ i, ∀ j ∈ U.index a i, U.slot j ∈ S) :
    (∑ s ∈ S, ∑ i, (U.orderAt a s i : ℝ)) = U.area a := by
  rw [Finset.sum_comm, area]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [orderAt,total,Nat.cast_sum,apply_ite Nat.cast,Nat.cast_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j hj =>
    Finset.sum_ite_eq_of_mem S (U.slot j) (fun _ => (U.depth a i j : ℝ)) (hs i j hj)

def Enclosed (S : α → Finset (Jets.Slot v.resPrime K)) :=
  ∀ a ∈ R.parts, ∀ i, ∀ j ∈ U.index a i, U.slot j ∈ S a

omit [LinearOrder β] in
theorem staged (T : Frame Z.series P b) (I : Sector) (t : α → ℝ)
    (E : γ → Column N → 𝓞 K) (hs : U.Enclosed S) :
    (U.separate T I t).pull (packet (v.resPrime.val ^ b.n) E) ≤
      R.parts.sup fun a => Stage.Lifts.original T I (S a) E (U.orderAt a)
        (Strip.rect b (R.band a) (t a)) := by
  rw [separate,bundle,pull_finset_sup]
  refine Finset.sup_le fun i _ => ?_
  rw [pull_pull (((U.marker T I t i).pull T.lit)) (coordinate _ i)]
  change ((U.marker T I t i).pull T.lit).pull
    (fun _ => form (v.resPrime.val ^ b.n) (E i)) ≤ _
  rw [marker,pull_finset_sup,pull_finset_sup]
  refine Finset.sup_mono_fun fun a ha => ?_
  let g := Strip.rect b (R.band a) (t a)
  rw [aligned,pull_finset_sup,pull_finset_sup]
  refine Finset.sup_le fun j hj => ?_
  rw [← arithmetic_row T I (E i),← U.at_slot ha hj]
  refine le_trans ?_ (Finset.le_sup (f:=fun s =>
    (observations T I s E (U.orderAt a s) g).pull (literals T (Column N))) (hs a ha i j hj))
  exact pull_mono _ (Finset.le_sup (f:=fun k =>
    read T I (U.slot j) (U.orderAt a (U.slot j) k) (P.of ∘ E k) g) (Finset.mem_univ i))

#print axioms staged
end Channels
end ErdosWoods.Comparison.Orders.Jet
