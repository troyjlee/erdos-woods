import RelativeHistory
import RelativeEarlier

/-!
# Accumulating bounds along a history

Store a cumulative valuation for each request, indexed by its
multiplicity so far. A second occurrence may have a smaller marginal
value. Processing the packet by increasing stage preserves every
strictly earlier kernel equation needed in a shifted estimate.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Relative
open NumberField Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ErdosWoods.Comparison.Orders.Symmetric
open ErdosWoods.Comparison.Four.Spectral (Size)
open scoped Classical
variable {p : Nat.Primes} {K : Type} [Field K]

theorem packet_order (s : Size) (p : Nat.Primes) (j : Bool ≃ (K →+* ℂ_[p])) (u : ℝ) :
    (Haar.packet s p j u).Pairwise fun i k => i.1 ≤ k.1 := by
  have head {n : ℕ} {i} (h : i ∈ Haar.stage s p j u n) : i.1 = n := by
    rw [Haar.stage,List.mem_append] at h
    rcases h with h|h <;> rw [(List.mem_replicate.mp h).2]
  rw [Haar.packet,Haar.batches,List.pairwise_flatMap]
  refine ⟨?_,List.pairwise_le_range.imp ?_⟩
  · intro n _
    simp [Haar.stage,List.pairwise_append,List.mem_replicate]
  intro m n h x hx y hy
  rwa [head hx,head hy]

def containsEarlier (R L : List (Slot p K)) (i : Slot p K) : Prop :=
  ∀ j ∈ R, j.1 < i.1 → j ∈ L

variable (R : List (Slot p K)) (W : Slot p K → ℕ → ℝ)

def accrued (L : List (Slot p K)) :=
  ∑ i ∈ R.toFinset, discount i (W i (L.count i))

theorem accrued_step (L : List (Slot p K)) {i : Slot p K} (hi : i ∈ R) :
    accrued R W (i::L) = accrued R W L + discount i (W i (L.count i+1)-W i (L.count i)) := by
  have h (j : Slot p K) :
      discount j (W j ((i::L).count j)) = discount j (W j (L.count j)) +
        if i = j then discount i (W i (L.count i+1)-W i (L.count i)) else 0 := by
    by_cases e : i = j
    · subst j
      rw [ite_eq_left rfl,List.count_cons_self]
      unfold discount
      ring
    rw [List.count_cons_of_ne e,ite_eq_right e,add_zero]
  unfold accrued
  simp_rw [h]
  rw [sum_add_distrib,sum_ite_eq,ite_eq_left (List.mem_toFinset.mpr hi)]

variable [NumberField K] (P : Prism p K) (D : Slot p K → Pairing P.R)

def increments : Prop :=
  ∀ i L, L.count i < R.count i → containsEarlier R L i →
    ∃ z, VExact p.val (P.ev i (D i).det) (2*z) ∧
      bound P D L i (z+(W i (L.count i+1)-W i (L.count i)))

variable {P D R W} {T : Pairing P.R} {x : ℝ} {y : ℕ → ℝ}

theorem history_accrued (base : ∀ i, W i 0 = 0) (inc : increments R W P D)
    {L} (H : History P D L T x y)
    (ord : L.Pairwise fun i j => j.1 ≤ i.1)
    (cnt : ∀ i, L.count i ≤ R.count i)
    (low : ∀ i ∈ L, containsEarlier R L i) : accrued R W L ≤ x := by
  induction H with
  | start => simp [accrued,base,discount]
  | @append L T x y i M A B H k ih =>
    obtain ⟨hmain,hrest⟩ := List.pairwise_cons.mp ord
    have hi := cnt i
    rw [List.count_cons_self] at hi
    have hmem := List.count_pos_iff.mp (show 0 < R.count i by omega)
    have small (j : Slot p K) (hj : j ∈ R) (hlt : j.1 < i.1) : j ∈ L :=
      (List.mem_cons.mp (low i List.mem_cons_self j hj hlt)).resolve_left
        (fun e => hlt.ne (congrArg Prod.fst e))
    have pastBound := ih hrest (fun j => ((List.sublist_cons_self i L).count_le j).trans (cnt j))
      (fun j hj k hk hkj => small k hk (hkj.trans_le (hmain j hj)))
    obtain ⟨z,hz,hb⟩ := inc i L hi small
    rw [accrued_step R W L hmem]
    exact add_le_add pastBound (pivot_lower H.basis k hz hb)

theorem history_lower (base : ∀ i, W i 0 = 0) (inc : increments R W P D)
    (ord : R.Pairwise fun i j => i.1 ≤ j.1) (H : History P D R.reverse T x y) :
    (∑ i ∈ R.toFinset, discount i (W i (R.count i))) ≤ x := by
  have h := history_accrued base inc H ord.reverse (by simp)
    (fun _ _ _ hj _ => List.mem_reverse.mpr hj)
  simpa only [accrued,List.count_reverse] using h

#print axioms history_lower
end ErdosWoods.Comparison.Orders.Relative
