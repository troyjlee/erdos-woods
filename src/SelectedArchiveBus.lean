import OrdersChannelSlots
import OrdersContacts

/-! # Channels grouped by distinct arithmetic slots -/

set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Jet
open NumberField Finset OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone ProbeCalculus Jets WindowPrice
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {P : Prism v.resPrime K}
variable {α γ : Type} {R : Panels (v := v) P α}

namespace Channels

/-- A separate list of slots on each packet and panel, with repetition
  denoting multiplicity. -/
def booked (R : Panels (v := v) P α) (L : α → γ → List (Slot v.resPrime K)) :
    Channels R γ (Slot v.resPrime K) where
  index a i := (L a i).toFinset
  slot := id
  depth a i j := (L a i).count j
  inj _ _ _ := Function.injective_id.injOn
  pos _ _ _ _ h := List.count_pos_iff.mpr (List.mem_toFinset.mp h)

theorem booked_at (L : α → γ → List (Slot v.resPrime K)) {a : α}
    (ha : a ∈ R.parts) (j : Slot v.resPrime K) (i : γ) :
    (booked R L).orderAt a j i = (L a i).count j := by
  by_cases h : j ∈ (L a i).toFinset
  · exact (booked R L).at_slot ha (i := i) (j := j) h
  · rw [orderAt,List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr h)]
    refine sum_eq_zero fun k hk => ite_eq_right fun e => h ?_
    change k = j at e
    exact e ▸ hk

end Channels

private theorem upper_triangle {J : Type} [LinearOrder J] (s : Finset J)
    (f : J → J → ℝ) (hs : ∀ i j, f i j = f j i) (hd : ∀ i, f i i = 0) :
    (∑ i ∈ s, ∑ j ∈ s.filter (· < i), f i j) =
      (∑ i ∈ s, ∑ j ∈ s, f i j)/2 := by
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_two]
  have rev : (∑ i ∈ s, ∑ j ∈ s.filter (· < i), f i j) =
      ∑ i ∈ s, ∑ j ∈ s.filter (i < ·), f i j := by
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]
  conv_lhs => rhs; rw [rev]
  simp only [sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with l|l|l
  · simp [l,not_lt.mpr l.le]
  · subst j; simp [hd]
  · simp [l,not_lt.mpr l.le]


private theorem prior_list (j : Slot v.resPrime K) (L : List (Slot v.resPrime K)) :
    prior P j L = (L.map (contact P j)).sum := by
  induction L <;> simp_all

private theorem list_count (L : List (Slot v.resPrime K))
    (f : Slot v.resPrime K → ℝ) :
    (L.map f).sum = ∑ i ∈ L.toFinset, (L.count i:ℝ)*f i := by
  rw [sum_list_map_count]
  refine sum_congr rfl fun i _ => ?_
  rw [nsmul_eq_mul]
  apply congrArg (fun n : ℕ => (n:ℝ)*f i)
  exact List.countP_congr (fun _ _ => by simp only [beq_iff_eq])

private theorem double_count (L : List (Slot v.resPrime K)) :
    cross P L L = ∑ i ∈ L.toFinset, ∑ j ∈ L.toFinset,
      (L.count i:ℝ) * (L.count j * contact P i j) := by
  rw [cross,list_count]
  refine sum_congr rfl fun i _ => ?_
  rw [prior_list,list_count,mul_sum]

namespace Channels
variable [LinearOrder (Slot v.resPrime K)]
theorem booked_contacts (R : Panels (v := v) P α)
    (L : α → γ → List (Slot v.resPrime K)) (a : α) (i : γ) :
    let U := booked R L
    contacts P (U.depth a i) (U.index a i) U.slot = interaction P (L a i) := by
  rw [interaction,double_count]
  refine upper_triangle _ (fun j k => ((booked R L).depth a i j : ℝ) *
    ((booked R L).depth a i k * contact P j k)) ?_ ?_
  · intro j k
    rw [contact_comm P k j]
    ring
  · intro j
    simp

theorem booked_fee [Fintype γ] (R : Panels (v := v) P α)
    (L : α → γ → List (Slot v.resPrime K)) (a : α) :
    (booked R L).fee a = ∑ i, interaction P (L a i) :=
  sum_congr rfl fun i _ => booked_contacts R L a i
end Channels

#print axioms Channels.booked_fee
end ErdosWoods.Comparison.Orders.Jet
