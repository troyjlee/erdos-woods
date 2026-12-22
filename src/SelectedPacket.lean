import SelectedPeriods
import SelectedPairs

/-!
# The relative packet at a base frequency

Each nonzero order contributes that many copies of its coefficient-field
slot. The packet uses the two actual branches, in either orientation,
and covers every frequency above one over the fundamental period.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Haar
open NumberField Finset OAI.NumberTheory.Beal.Jets ErdosWoods.Comparison.Orders.Symmetric
open ErdosWoods.Comparison.Four.Spectral (Size)
open scoped Classical

variable (s : Size) (p : Nat.Primes) {K : Type} [Field K]
  (j : Bool ≃ (K →+* ℂ_[p]))

def stage (u : ℝ) (i : ℕ) : List (Slot p K) :=
  List.replicate (multiplicity s p false i u) (i,j false) ++
  List.replicate (multiplicity s p true i u) (i,j true)

def packet (u : ℝ) : List (Slot p K) := batches 10 (stage s p j u)

theorem stage_empty {i : ℕ} {u : ℝ} (hi : 10 ≤ i) (hu : 1 ≤ u) :
    stage s p j u i = [] := by
  simp [stage,closed s p _ hi hu]

theorem stage_count (i k : ℕ) (u : ℝ) (b : Bool) :
    (stage s p j u i).count (k,j b) =
      if k = i then multiplicity s p b k u else 0 := by
  cases b <;> by_cases h : k = i <;>
    simp [stage,List.count_replicate,h,Ne.symm]

theorem packet_count (i : ℕ) {u : ℝ} (hu : 1 ≤ u) (b : Bool) :
    (packet s p j u).count (i,j b) = multiplicity s p b i u := by
  rw [packet,batches_count]
  simp only [stage_count,sum_ite_eq,mem_range]
  split
  · rfl
  · next h => exact (closed s p b (not_lt.mp h) hu).symm

theorem packet_index {u : ℝ} (hu : 1 ≤ u) {x : Slot p K}
    (hx : x ∈ packet s p j u) : x.1 < 10 := by
  obtain ⟨i,w⟩ := x
  obtain ⟨b,rfl⟩ := j.surjective w
  by_contra h
  have hm := List.count_pos_iff.mpr hx
  rw [packet_count s p j i hu b,closed s p b (not_lt.mp h) hu] at hm
  exact Nat.lt_irrefl _ hm

variable [NumberField K] (P : Prism p K)

theorem stage_interaction (u : ℝ) (i : ℕ) :
    interaction P (stage s p j u i) =
      (multiplicity s p false i u:ℝ) * multiplicity s p true i u *
        contact P (i,j false) (i,j true) := by
  rw [stage,interaction_add,interaction_repeat,interaction_repeat,cross_repeat,zero_add,
    zero_add,contact_comm,mul_comm (multiplicity s p true i u:ℝ)]

theorem stage_cross (u : ℝ) (i k : ℕ) :
    cross P (stage s p j u i) (stage s p j u k) =
      ∑ b : Bool, ∑ c : Bool, (multiplicity s p b i u:ℝ) * multiplicity s p c k u *
        contact P (i,j b) (k,j c) := by
  simp only [stage,cross_left,cross_right,cross_repeat,Fintype.sum_bool]
  ring

theorem interaction_expansion {u : ℝ} (hu : 1 ≤ u) :
    interaction P (packet s p j u) =
      (∑ i ∈ range 10, (multiplicity s p false i u:ℝ) * multiplicity s p true i u *
        contact P (i,j false) (i,j true)) +
      ∑ e ∈ range 10, ∑ b : Bool, ∑ c : Bool, ∑ i ∈ range 10,
        (multiplicity s p b (i+(e+1)) u:ℝ) * multiplicity s p c i u *
          contact P (i+(e+1),j b) (i,j c) := by
  rw [packet,interaction_batches P _ _ (fun i hi => stage_empty s p j hi hu)]
  simp_rw [stage_interaction,stage_cross]
  congr 1
  apply sum_congr rfl
  intro e _
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_comm

#print axioms packet_count
#print axioms interaction_expansion
end ErdosWoods.Comparison.Orders.Haar
