import OrdersStageSlots

/-! # Total orders and the effect of a common scalar on a packet -/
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

variable {S : Finset (Jets.Slot p K)} {l h : List (Jets.Slot p K)}
variable {f : Strip b} {c : 𝓞 K}
variable {F : Jets.Slot p K → Pairing P.R}

namespace Stage
variable {A : β → Stage P} {d : Column N → ℝ}
variable {Y : Jets.Slot p K → Column N → Column N → 𝓞 K}
variable {E : γ → Column N → 𝓞 K} {w : Jets.Slot p K → γ → ℕ}


theorem active_total {α : Type} [Fintype α] {w : α → ℕ} (h : ∀ i, w i ≤ n) :
    (∑ j ∈ Finset.range n, (Fintype.card (Active w (j+1)) : ℝ)) =
      ∑ i, (w i : ℝ) := by
  have he (j : ℕ) : (Fintype.card (Active w (j+1)) : ℝ) =
      ∑ i, if j+1 ≤ w i then (1:ℝ) else 0 := by
    rw [Finset.sum_boole,Fintype.card_subtype]
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hf : ((Finset.range n).filter (fun j => j+1 ≤ w i)) = Finset.range (w i) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    have := h i
    omega
  rw [Finset.sum_boole,hf,Finset.card_range]

omit [NumberField K] [Fintype r] in
theorem changed_total (c : ∀ j, 0 < j → Change V q o U j) (hq : ∀ i, q i ≤ n) :
    (∑ i, (q i : ℝ)) = ∑ i, (o i : ℝ) := by
  have ho (i) : o i ≤ n := by
    by_contra! hh
    let x := (c (n+1) (by omega)).e.symm ⟨i,hh⟩
    exact (Nat.not_succ_le_self n) (x.property.trans (hq x.val))
  rw [← active_total hq,← active_total ho]
  exact Finset.sum_congr rfl fun j _ => by rw [Fintype.card_congr (c (j+1) (by omega)).e]

private theorem weighted_count (l : List (Jets.Slot p K))
    (hc : ∀ s ∈ l, s ∈ S) (w : Jets.Slot p K → ℝ) :
    (∑ s ∈ S, (l.count s : ℝ) * w s) = (l.map w).sum := by
  induction l with
  | nil => simp
  | cons s l ih =>
    have he (i : Jets.Slot p K) : ((s::l).count i : ℝ) * w i =
        (if s = i then w i else 0) + (l.count i : ℝ) * w i := by
      by_cases ha : s = i
      · subst i; simp; ring
      · simp [List.count_cons_of_ne ha,ha]
    simp_rw [he]
    rw [Finset.sum_add_distrib,ih (fun i hi => hc i (List.mem_cons_of_mem _ hi)),
      Finset.sum_ite_eq_of_mem S s w (hc s (by simp)),List.map_cons,List.sum_cons]

theorem weighted_order (hc : ∀ s ∈ l ++ h, s ∈ S) (n : ℕ) (a : P.R) :
    (∑ s ∈ S, (∑ i : Rows n, (order l h s i : ℝ)) * P.w s a) =
      prefixLoss P l h n a := by
  have hm := weighted_count l (fun i hi => hc i (List.mem_append_left _ hi)) (fun s => P.w s a)
  have ho := weighted_count h (fun i hi => hc i (List.mem_append_right _ hi)) (fun s => P.w s a)
  simp only [order,Nat.cast_add,Nat.cast_mul,Finset.sum_add_distrib,← Finset.sum_mul,
    row_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Symmetric.Rows]
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [hm,ho]
  unfold prefixLoss rank
  push_cast
  ring

variable (C : Lifts N A S c E w)

include C in
theorem Lifts.weight (s : Jets.Slot p K) (hs : s ∈ S) (hw : ∀ i, w s i ≤ n) :
    (∑ i, (w s i : ℝ)) =
      ∑ a, ∑ i : Rows (N a), (order (A a).main (A a).offset s i : ℝ) := by
  rw [changed_total (C.lift s hs).layer hw,Fintype.sum_sigma]
  rfl

include C in
theorem sum_mass (hw : ∀ s ∈ S, ∀ i, w s i ≤ n)
    (hc : ∀ a, ∀ s ∈ (A a).main ++ (A a).offset, s ∈ S) :
    (∑ s ∈ S, ∑ i, (w s i : ℝ)) = ∑ a, (A a).mass (N a) := by
  simp_rw [mass]
  rw [Finset.sum_congr rfl (fun s hs => C.weight s hs (hw s hs)),Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => order_total (hc a) _

include C in
theorem sum_prefix (hw : ∀ s ∈ S, ∀ i, w s i ≤ n)
    (hc : ∀ a, ∀ s ∈ (A a).main ++ (A a).offset, s ∈ S) (a : P.R) :
    (∑ s ∈ S, (∑ i, (w s i : ℝ)) * P.w s a) =
      ∑ k, prefixLoss P (A k).main (A k).offset (N k) a := by
  rw [Finset.sum_congr rfl (fun s hs => congrArg (· * P.w s a) (C.weight s hs (hw s hs)))]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by
    simpa only [Finset.sum_mul] using weighted_order (hc k) (N k) a

#print axioms sum_mass
#print axioms sum_prefix
end Stage
end ErdosWoods.Comparison.Orders.Jet
