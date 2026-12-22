import OrdersEarlier

/-!
# Charging the readings on the upper part of each band

This estimate separates the free upper interval of each observation
from a bounded bottom interval used for the actual volume calculation.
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
variable {α γ : Type} [Fintype α] [Fintype γ]
variable {V : α → r → 𝓞 K} {U : γ → r → 𝓞 K} {q : α → ℕ} {o : γ → ℕ}

open OAI.NumberTheory.Transcendence.Arith ErdosWoods.Comparison.Orders.Symmetric
variable {β : Type} [LinearOrder β] [Fintype β] {N : β → ℕ}
variable {m : ℕ} [NeZero m]


theorem exposure_raise (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n)
    (v : r → 𝓞 K) {f : Strip b} (hf : f ≤ g) :
    (exposure T I s j v g).defect (exposure T I s j v f) ≤ j * (g.area-f.area) := by
  refine le_trans (defect_pull_le _ _ _) (le_trans (defect_pull_le _ _ _) ?_)
  rw [defect_of_ge (T.jet_mono I s j hf),cap T I hs hj,cap T I hs hj,mul_sub]

theorem count_total (l : List (Jets.Slot p K)) (S : Finset (Jets.Slot p K))
    (h : ∀ s ∈ l, s ∈ S) :
    (∑ s ∈ S, (l.count s : ℝ)) = l.length := by
  induction l with
  | nil => simp
  | cons s l ih =>
    have hc (a : Jets.Slot p K) : ((s::l).count a : ℝ) = (l.count a : ℝ) + if s = a then 1 else 0 := by
      by_cases ha : s = a
      · subst a; simp
      · simp [List.count_cons_of_ne ha,ha]
    simp_rw [hc]
    rw [Finset.sum_add_distrib,ih (fun i hi => h i (List.mem_cons_of_mem _ hi)),
      Finset.sum_ite_eq_of_mem S s (fun _ => (1:ℝ)) (h s (by simp)),List.length_cons,Nat.cast_add,Nat.cast_one]

variable {S : Finset (Jets.Slot p K)} {l h : List (Jets.Slot p K)}

theorem order_total (hc : ∀ s ∈ l ++ h, s ∈ S) (n : ℕ) :
    (∑ s ∈ S, ∑ i : Rows n, (order l h s i : ℝ)) = volumeWeight l h n := by
  have hm := count_total l S (fun i hi => hc i (List.mem_append_left _ hi))
  have ho := count_total h S (fun i hi => hc i (List.mem_append_right _ hi))
  simp only [order,Nat.cast_add,Nat.cast_mul,Finset.sum_add_distrib,← Finset.sum_mul,
    row_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Symmetric.Rows]
  rw [← Finset.mul_sum,← Finset.mul_sum,hm,ho]
  unfold volumeWeight rank
  push_cast
  ring

def blockView (S : Finset (Jets.Slot p K)) (l h : List (Jets.Slot p K))
    (V : Jets.Slot p K → Rows n → r → 𝓞 K) (g : Strip b) :=
  S.sup fun s => Finset.univ.sup fun i => exposure T I s (order l h s i) (V s i) g

theorem block_raise (hc : ∀ s ∈ l ++ h, s ∈ S) (hs : ∀ s ∈ S, s.1 ≤ b.shifts)
    (hn : 2*(n*l.length+h.length) ≤ b.n)
    (V : Jets.Slot p K → Rows n → r → 𝓞 K) {f : Strip b} (hf : f ≤ g) :
    (blockView T I S l h V g).defect (blockView T I S l h V f) ≤
      volumeWeight l h n * (g.area-f.area) := by
  rw [← order_total hc,Finset.sum_mul]
  refine le_trans (defect_finset_sup _ _ _) (Finset.sum_le_sum fun s hs' => ?_)
  rw [Finset.sum_mul]
  exact (defect_finset_sup _ _ _).trans (Finset.sum_le_sum fun i _ =>
    exposure_raise T I (hs s hs') (limit_order l h s hn i) (V s i) hf)

#print axioms block_raise
end ErdosWoods.Comparison.Orders.Jet
