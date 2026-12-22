import LocalPositive
import SpectralComparison

/-!
# The relative scalar charge in each rational characteristic

This decomposes the two finite terms of equation (4) place by place.
A different contributes once to each column and once to the unordered
equal-shift pair. Unequal shifts are summed over prime powers, with the
factors for their residue embeddings already in Finite.pair.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Finset Real OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open scoped Classical
namespace Prices

def primes (s : Size) (y : ℕ) : Finset ℕ :=
  relevant s y ∪ (range (limit s+1)).filter Nat.Prime

theorem subset (s : Size) (y : ℕ) : relevant s y ⊆ primes s y := subset_union_left

theorem prime (s : Size) (y : ℕ) : ∀ p ∈ primes s y, Nat.Prime p := by
  intro p hp
  rcases mem_union.mp hp with h|h
  · exact relevant_prime h
  exact (mem_filter.mp h).2

structure Covers (s : Size) (A : Finset ℕ) : Prop where
  only : ∀ p ∈ A, Nat.Prime p
  two : 2 ∈ A
  three : 3 ∈ A
  powers : ∀ v ∈ Contacts.powers s, v.1 ∈ A

theorem covers (s : Size) (y : ℕ) : Covers s (primes s y) := by
  have hlim : 3 ≤ limit s := by unfold limit; omega
  have aux {p : ℕ} (hp : Nat.Prime p) (hle : p ≤ limit s) : p ∈ primes s y :=
    mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle),hp⟩)
  refine ⟨prime s y,aux Nat.prime_two (by omega),aux Nat.prime_three hlim,?_⟩
  rintro ⟨p,e⟩ h
  obtain ⟨hp,he,hq⟩ := Contacts.powers_mem.mp h
  apply aux hp
  exact (le_self_pow₀ hp.one_le he.ne').trans hq

def shiftsAt (s : Size) (p : ℕ) : ℝ :=
  ((Contacts.powers s).map fun v =>
    if p = v.1 then (Finite.pair s v.1 (v.1^v.2):ℝ) else 0).sum

def contact (s : Size) (p : ℕ) : ℝ :=
  Local.delta p * Contacts.T s 1 5 1 + shiftsAt s p

def fee (s : Size) (p : ℕ) : ℝ :=
  contact s p / 2 + (∑ b : Bool, Local.delta p * (Finite.square s (power b):ℝ)) / 4

variable {s : Size} {A : Finset ℕ}

theorem split_fee (s : Size) (p : ℕ) :
    fee s p = (Finite.base s:ℝ)*Local.delta p + shiftsAt s p / 2 := by
  unfold fee contact Finite.base
  rw [Fintype.sum_bool]
  simp only [power,↓reduceIte,Bool.false_eq_true]
  push_cast
  ring

theorem different_sum (h : Covers s A) :
    ∑ p ∈ A, Local.delta p * log p = log 2 + log 3/2 := by
  have split (p : ℕ) : Local.delta p * log p =
      (if p = 2 then log 2 else 0) + (if p = 3 then log 3/2 else 0) := by
    unfold Local.delta
    split_ifs <;> subst_vars <;> first | contradiction | norm_num <;> ring
  simp_rw [split]
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq',ite_eq_left h.two,ite_eq_left h.three]

theorem shifts_sum (h : Covers s A) :
    ∑ p ∈ A, shiftsAt s p / 2 * log p =
      ((Contacts.powers s).map fun v => (Finite.shiftCost s v:ℝ)*log v.1).sum := by
  let f := fun (p : ℕ) (v : ℕ × ℕ) =>
    if p = v.1 then (Finite.shiftCost s v:ℝ)*log v.1 else 0
  have eq (p : ℕ) : shiftsAt s p / 2 * log p = ((Contacts.powers s).map (f p)).sum := by
    unfold shiftsAt
    rw [div_eq_mul_inv,← List.sum_map_mul_right,← List.sum_map_mul_right]
    apply congrArg List.sum
    apply List.map_congr_left
    intro v _
    simp only [f,Finite.shiftCost]
    split
    · subst p; push_cast; ring
    simp
  simp_rw [eq]
  rw [sum_list_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  unfold f
  rw [sum_ite_eq',ite_eq_left (h.powers v hv)]

theorem total (h : Covers s A) : ∑ p ∈ A, fee s p * log p = Finite.total s := by
  simp_rw [split_fee,add_mul,mul_assoc (Finite.base s:ℝ)]
  rw [sum_add_distrib,← mul_sum,different_sum h,shifts_sum h]
  rfl

#print axioms total
end Prices
end ErdosWoods.Comparison.Orders
