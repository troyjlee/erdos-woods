import OrdersContacts

/-!
# Exact grouping of unordered contacts by shift gap

Replicate each slot to its multiplicity. Split the interaction of the
resulting list into equal-shift contributions and ordered pairs of
different shifts. Padding beyond the support gives rectangular sums.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Haar
open NumberField Finset OAI.NumberTheory.Beal.Jets ErdosWoods.Comparison.Orders.Symmetric
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  (P : Prism p K)

theorem cross_left (L M N : List (Slot p K)) :
    cross P (L ++ M) N = cross P L N + cross P M N := by
  simp [cross]

theorem cross_right (L M N : List (Slot p K)) :
    cross P N (L ++ M) = cross P N L + cross P N M := by
  rw [cross_comm,cross_left,cross_comm P L,cross_comm P M]

theorem interaction_add (L M : List (Slot p K)) :
    interaction P (L ++ M) = interaction P L + (interaction P M + cross P M L) := by
  rw [interaction,interaction,interaction,cross_left,cross_right,cross_right,cross_comm P L M]
  ring

theorem cross_repeat (i j : Slot p K) (m n : ℕ) :
    cross P (List.replicate m i) (List.replicate n j) = (m:ℝ) * n * contact P i j := by
  have h : prior P i (List.replicate n j) = (n:ℝ) * contact P i j := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.replicate_succ,prior_cons,ih,Nat.cast_succ]; ring
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ,cross_cons,h,ih,Nat.cast_succ]; ring

theorem interaction_repeat (i : Slot p K) (m : ℕ) :
    interaction P (List.replicate m i) = 0 := by
  rw [interaction,cross_repeat,contact_self,mul_zero,zero_div]

def batches (N : ℕ) (L : ℕ → List (Slot p K)) := (List.range N).flatMap L

omit [NumberField K] in
theorem batches_succ (N : ℕ) (L : ℕ → List (Slot p K)) :
    batches (N+1) L = batches N L ++ L N := by
  simp [batches,List.range_succ]

omit [NumberField K] in
theorem batches_count (N : ℕ) (L : ℕ → List (Slot p K)) (x : Slot p K) :
    (batches N L).count x = ∑ i ∈ range N, (L i).count x := by
  induction N with
  | zero => simp [batches]
  | succ N ih => rw [batches_succ,List.count_append,ih,sum_range_succ]

theorem cross_batches (N : ℕ) (L : ℕ → List (Slot p K)) (M : List (Slot p K)) :
    cross P M (batches N L) = ∑ i ∈ range N, cross P M (L i) := by
  induction N with
  | zero => simp [batches,cross]
  | succ N ih => rw [batches_succ,cross_right,ih,sum_range_succ]

theorem interaction_triangle (N : ℕ) (L : ℕ → List (Slot p K)) :
    interaction P (batches N L) =
      ∑ i ∈ range N, (interaction P (L i) + ∑ j ∈ range i, cross P (L i) (L j)) := by
  induction N with
  | zero => simp [batches]
  | succ N ih => rw [batches_succ,interaction_add,cross_batches,ih,sum_range_succ]

theorem upper_range {N : ℕ} (k : ℕ) (f : ℕ → ℝ) (hf : ∀ i, N ≤ i → f i = 0) :
    ∑ i ∈ range N, (if k < i then f i else 0) = ∑ e ∈ range N, f (k+(e+1)) := by
  let g := fun i => if k < i then f i else 0
  have h : ∑ i ∈ range N, g i = ∑ i ∈ range (k+1+N), g i := by
    apply sum_subset (range_mono (by omega))
    intro i _ hn
    have hi : N ≤ i := by simpa using hn
    simp [g,hf i hi]
  have h₀ : ∑ i ∈ range (k+1), g i = 0 := by
    apply sum_eq_zero
    intro i hi
    exact ite_eq_right (not_lt.mpr (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [h,sum_range_add,h₀,zero_add]
  exact sum_congr rfl fun i _ => by simp [g,show k+1+i=k+(i+1) by omega]

theorem interaction_batches (N : ℕ) (L : ℕ → List (Slot p K))
    (h : ∀ i, N ≤ i → L i = []) :
    interaction P (batches N L) =
      (∑ i ∈ range N, interaction P (L i)) +
      ∑ e ∈ range N, ∑ i ∈ range N, cross P (L (i+(e+1))) (L i) := by
  rw [interaction_triangle,sum_add_distrib]
  congr 1
  let f := fun i j => cross P (L i) (L j)
  have eq (i) (hi : i ∈ range N) :
      ∑ j ∈ range i, f i j = ∑ j ∈ range N, if j < i then f i j else 0 := by
    rw [← sum_filter,show {j ∈ range N | j < i} = range i by
      ext j; simp only [mem_filter,mem_range]; have := mem_range.mp hi; omega]
  rw [sum_congr rfl eq,sum_comm]
  symm
  rw [sum_comm]
  exact sum_congr rfl fun j _ =>
    (upper_range j (fun i => f i j) (fun i hi => by simp [f,h i hi])).symm

#print axioms interaction_batches
end ErdosWoods.Comparison.Orders.Haar
